# The /atlas-team journal

One entry per iteration, appended by the loop (`.claude/skills/atlas-team/SKILL.md`, step 6).

## 2026-11-20 13:40 · close · T-ett-cbg-anchor
- result: 10/10 rows stated and anchored (Causal.CBG.ETTSection4, strict), all partial over an abstract Geometry until T-ett-port-e0; ETT 119 stated / 57 closed / 58 partial (was 109 / 57 / 48)
- findings: prop:Cauchy_non_max false with the literal C (counterexample on Minkowski space); prop:Cauchy_point_min vacuous with the literal C; proof gaps at l.2303, cor:ext_continue, theo:CBG's directed limit; rem:CBG_analytique needs A3/A4
- questions: OQ-25 (sing_α reading, model_corresponding scope), OQ-26 (the pgcd of defi:ppcm)
- audit: minor (round 1), folded into the curation
- gates: lean-causal ✓ (196 modules, 11926 decls, 0 strict sorry), roadmap ✓, atlas ✓, hub: no new red
- commits: 8e7e7ee 347e1cb 7c5ef82
- next: close T-ett-unanchored (p2), or set up T-bbs-ledger (p2, master); T-ett-port-e0 (p4) unlocks the 10 rows above

## 2026-11-20 14:27 · close · T-ett-unanchored
- result: 17/17 rows dealt with: 13 stated and partial (Causal.Remarks.BTZPoints, .Tarentin, .MassiveManifold, strict, sorry-free, unmarked), 4 not attempted with the missing infrastructure recorded (rem:terminology_borrowed_archytas_tarentum: no assertion; theo:geroch_mr, prop:GX_sing_dec: smooth structure; lem:vecteur: differentiable structure); ETT 131 stated / 57 closed / 70 partial (was 119 / 57 / 58)
- findings: rem:pas_plat (ii) a BTZ point does not violate causal plainness; cor:K_lorentzien's proof omits plainness; cexemple:misner_tarentin's inference needs J⁺(x) ∉ 𝓝 x; cor:massA_causalite's proof checks the wrong hypotheses; rem:recursion_these's hypotheses beyond A ∩ U₁ = ∅ unnecessary
- questions: OQ-27 (Misner J⁺), OQ-28 (regularity of 'Lorentzian'), OQ-29 (recursion seed), OQ-30 (anchor the informal FZenon remark?), OQ-31 (Archytas gloss)
- audit: minor (round 1: non-local witness overclaimed, hreg undisclosed, smoothness sentence, docstring contract), fixed by the closer, checked by the master
- gates: lean-causal ✓ (199 modules, 12014 decls, 0 strict sorry), roadmap ✓, atlas ✓, hub: no new red
- commits: 5e1b357 b2cbc51 458f216
- note: the lock's pid was a dead Bash subshell's ($$), so the liveness check could not see the previous iteration; this lock held the session process's pid instead
- next: set up T-bbs-ledger (p2, master, rule 4); the builder (T-atlas-lean-dag) comes due the iteration after

## 2026-11-20 14:36 · set up · T-bbs-ledger
- result: papers/bbs counted as an external paper (DEC-132, Barbot's DEC-34 wave 0 as the model): snapshot of colI_v1.tex, 71 bbs-prefixed labels, ledger rooted in lean-gx (71 statements, none Lean-stated), curation (4 rows proved where the argument is not a following proof environment, 2 open with no proof in the paper), a three-fragment reading map
- gaps left: the statement DAG has no edges (the authors' \ref's target secondary labels, unresolved by texgraph, as for Barbot); the atlas does not list bbs yet (extract.py PAPERS and hub.toml's "no ledger" badge are the builder's)
- audit: none (master set-up, no agent)
- gates: roadmap ✓, atlas ✓, papers_check all green, hub make -k check ALL GREEN; [gates] known_red emptied
- commits: 0e44367 6884f56
- next: build T-atlas-lean-dag (rule 3: no builder run in the last three iterations); give the builder the bbs listing too

## 2026-11-20 15:26 · build · T-atlas-lean-dag
- result: atlas: Lean dependency edges between labels, through principals (tools/doubledag.py), each with its witness chain (file:line), drawn on the statement DAG with toggle and legend; ETT 48 both / 1036 lean-only / 120 tex-only, Barbot 0 / 103 / 0, gx 29 / 890 / 26; Benzécri and bbs none yet; facts from lean-causal 5e1b357, lean-gx and lean-benzecri 18d8c16; default build Lean-free (make -C reports/atlas lean refreshes); bbs listed as a ledgered paper (71 rows)
- findings: 37 ETT curation decls carry a prose prefix "(related, curve reading (b), CausalScaffold.ChainsCurves)" and resolve to nothing (def:causally_complete 28, rem:causal_completeness_slightly_weaker 9); the committed GFN Bounds double DAG no longer matches its inputs (1,879 vs 2,344 mapped declarations); Benzécri's ledger maps no label to a declaration (names only in scope_notes)
- audit: builder self-check + master: two forced rebuilds byte-identical, headless Chromium 0 page errors
- gates: roadmap ✓, atlas ✓, hub make -k check all green
- commits: 8afcced aa2c707
- next: close T-ett-geroch-iii-i (rule 4); the planner comes due at the next iteration after (five iterations without one) — the three findings above are for it

## 2026-11-20 16:14 · close · T-ett-geroch-iii-i
- result: blocked on OQ-32: theo:geroch's (iii)⇒(i), and the equivalence, are FALSE as printed (chronological Minkowski space satisfies every hypothesis, (ii) and (iii), not (i); sorry-free, audited); the formalized theo:geroch_sing is false too (OQ-33), the paper's not refuted; Causal.LimitCurves graduated (sorry-free infrastructure); CausalScaffold.GerochCauchy holds the counterexample and a conjectured repair ('≤ closed', one open sorry)
- questions: OQ-32 (which repair, and does the compactness lemma hold), OQ-33 (local closedness in SingularFlatAxioms)
- audit: minor (round 1: repair overstated, a citation, a 'time function' wording), fixed by the closer
- gates: lean-causal ✓ (0 strict sorry in 199 files), roadmap ✓, atlas ✓ (Lean overlay refreshed), hub make -k check all green
- commits: 5cccb12 f2938c6
- note: the author's 1bc58a7 (waves of parallel targets, MAX_PARALLEL 6) landed mid-iteration; this iteration finished under the one-target protocol, the next runs as a wave
- next: plan (rule 2: five iterations without a planner run); the planner gets the atlas builder's findings (37 malformed ETT decls, stale GFN double DAG, Benzécri unmapped decls) and the BBS \ref-edge gap

## 2026-11-20 16:37 · plan · —
- result: planned 20 new targets, re-scoped 4 (24 -> 44), roadmap wave-ready (package / depends / exclusive); the loop's findings are targets (T-ett-curation-decls, T-bz-curation-decls, T-ledger-secondary-labels, T-gfn-doubledag-refresh)
- new needs-ruling: T-gfn-doubledag-refresh (regenerate the GFN double DAG or pin the 09-20 measurement), T-bbs-layer-home (BBS-Q1: lean-gx or a new lean-bbs), T-barbot-terminal (leave bucket T?)
- planner notes: package = "none" for master curation targets counts as one more package (cap 3); nothing promotes a planned target when its dependencies close, so chains (port-e0 -> port-e0-sfa) wait for a planner run; T-ett-minkowski-graduate is a graduation; T-ett-cbg-e0 would port a ~52k-line gx import cone
- gates: roadmap ✓, atlas ✓, hub make -k check all green
- commits: 81cb8fe
- wall time: 15:16–16:12; agents in parallel: 1 (planner, alone)
- next: wave of 6: T-ett-ruled-rows, T-bz-universal-cover, T-egf-package, T-ett-port-e0, T-3p1-theorem-m, T-ledger-secondary-labels

## 2026-11-20 17:39 · wave of 6 · T-ett-ruled-rows, T-ledger-secondary-labels, T-egf-package, T-ett-port-e0, T-bz-universal-cover, T-3p1-theorem-m
- T-ett-ruled-rows (master): closed 3/3 rows as DEC-7/DEC-8 rule (ETT 57 -> 60 closed)
- T-ledger-secondary-labels (master): texgraph resolves refs to a statement's secondary labels; bbs 0 -> 17 edges, ett +1; Barbot still 0 (its \preua proofs are not parsed: a separate gap, for the planner)
- T-egf-package (master): lean-egf created (Mathlib-only wave 0), make check green, EGF ledger rooted in it
- T-ett-port-e0: E₀ ported verbatim from gx (Causal.Port.E0*, Causal.E0.btzAxioms); defi:causal_E0 partial on readings OQ-34, OQ-35; audit minor (round 1)
- T-bz-universal-cover: closed 1/1 (Benzécri 36/38 closed), marked; universal cover ported Mathlib-only; audit minor (fixed at graduation)
- T-3p1-theorem-m: research partial: Theorem M's holonomy half proved (scaffold); Θ₋ = Θ₊ needs an HS²/ℝP¹/G̃ layer (for the planner); the notes' orientation conventions disagree (OQ-36); audit minor (round 1)
- gates: lean-causal ✓ (0 strict sorry, 202 files), lean-benzecri ✓, lean-gx ✓, lean-egf ✓, roadmap ✓, atlas ✓ (overlay refreshed, egf added), hub make -k check all green (papers-check red mid-wave only until the ledgers were regenerated after the work commits, as the protocol orders)
- commits: 25da51a 43c0840 4a0e1d4 0fe9136 2ed332b 7a47172 4f60649 cd18d22
- wall time: 16:39–17:39 (Paris); agents in parallel: 3 closers (+3 auditors), 3 master set-ups
- next: wave: T-ett-subextension,T-gx-spherical-cone,T-ett-minkowski-graduate,T-ett-k-borelien,T-gx-slsc-compact,T-ett-curation-decls
- for the planner: planned targets whose dependencies just closed (T-ett-port-e0-sfa, T-ett-e0-model-rows, T-egf-headline) are not promoted by the loop; a Θ-half target for Theorem M; Barbot's \preua proof parsing

## 2026-11-20 19:05 · wave of 6 · T-ett-curation-decls, T-ett-minkowski-graduate, T-ett-k-borelien, T-ett-subextension, T-gx-spherical-cone, T-gx-slsc-compact
- T-ett-curation-decls (master): the 37 prose-prefixed decls moved to notes (DEC-21); ledger.py check refuses a decl that is not a Lean name (fixture added); the stale registers `references` fixture repaired, so `make selftest` passes again
- T-ett-minkowski-graduate: audit minor (no closer: the file was sorry-free but unaudited); Causal.MinkowskiMeasure graduated, docstrings and 7 stale references fixed, the row explicitly partial (instance only), bucket D
- T-ett-k-borelien: rem:K_borelien FALSE as printed (Minkowski space with spokes, local, from a non-Borel subset of ℝ); strongest true forms proved; audit minor (round 1)
- T-ett-subextension: both rows anchored over the CBG geometry (partial until T-ett-cbg-e0); the abstract cauchy_pgcd refuted for non-local causalities (directional and morphism-requiring symmetric readings; the generated equivalence not refuted); audits minor (2 rounds)
- T-gx-spherical-cone: (SO(4), 𝕊³), spherical cones, cone-angle invariance, Thurston suspension (strict); TroyanovSuspensionTheoremS3 stated (2 tagged sorrys); readings OQ-37; audit minor (round 1)
- T-gx-slsc-compact: the Griffiths twin cone (compact Peano continuum) refutes the iff, sorry-free, self-contained non-null-homotopy; audit minor
- gates: lean-causal ✓ (0 strict sorry, 206 files), lean-gx ✓ (0 strict sorry, 48 files), roadmap ✓, atlas ✓, selftest ✓, hub make -k check all green
- commits: 68ad60e 04ac55f acab730 8ecc33f 491f924 7d7d6fa 24d9429 11f649a b308ecb 5cefc9a
- wall time: 17:41–19:05 (Paris); agents in parallel: 4 closers + 1 auditor-only target, 9 audits (incl. 1 re-audit), 1 master target
- next: wave: T-ett-deux-pushup,T-bz-curation-decls,T-bz-chapter2,T-syracuse-package,T-yamabe-package

## 2026-11-20 19:47 · wave of 5 · T-ett-deux-pushup, T-bz-curation-decls, T-bz-chapter2, T-syracuse-package, T-yamabe-package
- T-ett-deux-pushup: rem:deux_pushup's independence witnessed in the library's reading; the plain-without-push-up witness is NON-local, necessarily (on T1: absolutely minimal + causally plain ⇒ push-up); OQ-39 (with OQ-18); audit minor; kept in the scaffold — graduation deferred because /ett-programme's closers were working in lean-causal (strict library frozen)
- T-bz-curation-decls (master): the 36 closed Benzécri rows name their declarations (checked against the environment)
- T-bz-chapter2 (master; the transcription drafted by an agent from the page images, snapshotted, labelled and ledgered by the master): Chapter 2, pp. 246–259, 28 rows (66 total), TO BE CHECKED BY THE AUTHOR; result B leaves T; editorial choices OQ-38
- T-syracuse-package, T-yamabe-package (master): lean-syracuse, lean-yamabe (Mathlib-only wave 0), make check green, Dropbox-ignored, ledgers rooted in them
- protocol change mid-wave: c6dc0bb (the author's /ett-programme) moved /atlas-team to path leases, `git commit --only` and per-paper ledger rebuilds; applied from 041ae20 on
- gates: lean-syracuse ✓, lean-yamabe ✓, lean-causal: DeuxPushup typechecked (warningAsError), package check deferred (programme closers active); roadmap ✓, atlas ✓; hub: papers-check RED for papers/sbierski-mghd and papers/ers-predictability only — /ett-programme's papers (its lease), stale after my lean-causal commit 286cebe; the programme loop rebuilt them on request (89d49b8): papers_check all green again before the push
- commits: cef20e6 0b6a128 979b864 041ae20 2492979 286cebe 8bd43e5 bed0110 673464a
- wall time: 19:07–20:40 (Paris); agents in parallel: 1 closer + 1 transcriber, 1 audit, 4 master set-ups
- next: wave: T-ett-gxsingular-dec25; owed: graduate CausalScaffold.DeuxPushup at the next lean-causal integration with no programme closer in the package; planned targets with done dependencies await a planner run

## 2026-11-20 20:14 · plan · —
- result: 44 -> 69 targets (18 ready, 18 planned, 6 needs-ruling, 4 blocked); promoted the targets the last waves unblocked; a full Benzécri Chapter 2 plan; first targets for lean-syracuse and lean-yamabe; Theorem M's Θ-half layers; follow-ups as targets (DeuxPushup graduation gated on lean-causal being free, pgcd retirement, Barbot proof macros, hub.toml refresh); nothing duplicating /ett-programme's roadmap
- new needs-ruling: T-yamabe-scope (which §6 analysis is a named external), T-egf-families (the two spectral-gap theorems: externals or proved), T-bz-transcription-check now covering Chapter 2
- gates: roadmap ✓, atlas ✓, hub make -k check all green
- commits: 4d9a2da
- wall time: 19:50–20:40 (Paris); agents: 1 (planner, alone)
- next: wave: T-egf-headline,T-bz-c2-poches,T-bz-c2-mesure,T-gx-cone-football,T-syr-base,T-yamabe-quotient (no lean-causal: /ett-programme's closers are there)

## 2026-11-20 21:25 · wave of 6 · T-syr-base, T-gx-cone-football, T-yamabe-quotient, T-bz-c2-poches, T-bz-c2-mesure, T-egf-headline
- T-syr-base: def:define_n__n_ closed; def:ring_define, def:ring_define_2, lem:base, lem:ring_maps_rhs_n_ partial on findings of the printed text (f_A's cases swapped; T_A undefined at −1/3 when 3 is a unit; Z/2Z is a Z/2Z-ring with 2 = 0), strongest true forms proved, OQ-42; audit major (an accidental bold mark), round 1, AUDIT-2 clean; ledger.py learned `class` and `scoped`
- T-gx-cone-football: the football F_θ, the first IsConeSphere with genuine cone points; cex:start_singular_manifold_homeomorphic stays partial (s = 2 < 3); audit minor
- T-yamabe-quotient: lem:stability and rem:sign proved over an abstract measured model, partial pending T-yamabe-scope and OQ-44; eq:hoelder's boundary line false as printed (exponent 1/(N−1), sharp); audit minor, round 1
- T-bz-c2-poches: closed 7/7 (Ch. 2 § 1); the unlabelled examples need p injective (OQ-46); audit minor, round 1
- T-bz-c2-mesure: closed 5/5 (Ch. 2 § 2, Déf. 1–4, Prop. 1); property 1° fails in dimension 0 (OQ-45), to be passed to the T-bz-c2-proprietes and T-bz-c2-hilbert dispatches; audit minor, round 1; owed: Poches and Mesure both prove the chart change on a projective segment and GS(E)'s action on closed segments (kb 0006), keep one copy in a later target
- T-egf-headline: closed 2/4 — theo:universality_true (Lean ≥ paper; the general form needs only γ₀ < ∞, γₙ → 0) and def:summably_mixing; def:egf, def:universal_family partial on OQ-48–50; both marks rest on the confirmation OQ-47; audits minor (round 1), minor (wording, fixed at graduation)
- gates: lean-syracuse ✓, lean-gx ✓, lean-yamabe ✓, lean-benzecri ✓ (0 sorry, 31 strict files), lean-egf ✓ (0 sorry, 130 strict declarations), roadmap ✓, atlas ✓ (Lean overlay refreshed for the wave's six papers; the four lean-causal papers' overlay left stale for /ett-programme), hub make -k check all green
- commits: 895d501 f382449 e4e12c0 4621f2b 254419e 245693e a3690fd 742a9c5 599595d b62ca3a
- wall time: 20:16–21:25 (Paris); agents in parallel: 6 closers, 8 audits (2 re-audits), 5 fix rounds
- next: wave: T-ett-deux-pushup-graduate (exclusive in lean-causal, coordinated with /ett-programme), T-gx-troyanov-triangle, T-bz-c2-projection, T-bbs-triage, T-barbot-proof-macros (the builder T-atlas-hub-refresh if due)

## 2026-11-20 23:10 · wave of 6 · T-ett-deux-pushup-graduate, T-barbot-proof-macros, T-bbs-triage, T-atlas-hub-refresh, T-bz-c2-projection, T-gx-troyanov-triangle
- T-ett-deux-pushup-graduate (master): Causal.DeuxPushup strict (file move, no statement changed); rem:deux_pushup stays partial (OQ-39); done in a window /ett-programme opened for it, lean-causal leased and handed back
- T-barbot-proof-macros (master): texgraph reads a paper's proof macros (`proof_macros` in ledger.toml); papers/barbot 0 → 17 dependencies, 28/44 statements with a proof; ledger check fails on a macro that opens no proof (fixture); every other ledger byte-identical
- T-bbs-triage (master): 71 rows bucket D, each with its REVIEW §A row, layer and wave; no row needs only L0–L1, so bbs close targets wait on BBS-Q1 (T-bbs-layer-home)
- T-atlas-hub-refresh (builder): hub.toml current; lib cards for every package; two -B rebuilds byte-identical, 0 page errors (re-checked by the master)
- T-bz-c2-projection: Ch. 2 § 3 Prop. 1 proved sorry-free for n ≥ 1, unmarked, partial on OQ-45 (a) (false as printed for n = 0); a slip in the printed 1°; audit minor, fixed at graduation
- T-gx-troyanov-triangle: Troyanov's theorem for s = 3 (GX.troyanovTheorem_three, exactly TroyanovTheorem at s = 3) by doubling a spherical triangle, sorry-free; Troyanov reduced to s ≥ 4; cex row stays partial; audit minor, fixed at graduation; owed to T-gx-troyanov: l.1930's bound against MR1005085
- gates: lean-causal ✓, lean-benzecri ✓, lean-gx ✓, roadmap ✓, atlas ✓ (overlay refreshed for lean-gx, lean-benzecri; lean-causal's stays stale while /ett-programme holds it); hub: papers_check all green, one red not this wave's (gate-tests: /ett-programme's in-flight ladder.toml not re-emitted, its lease)
- commits: c628a74 d2af417 5c3474e a06acc2 dbccb84 6d457b8 d6cd71b 6195fbb 3591466 bd9c8f8
- wall time: 21:23–23:10 (Paris); agents in parallel: 2 closers + 1 builder, 2 audits; 4 master targets
- coordination: shared cap 6 with /ett-programme (3 + 3, then 1 + 5); OQ-id race caught before it landed (the programme's rows renumbered OQ-51, OQ-52)
- next: plan — the only ready closers are in lean-causal (T-ett-port-e0-sfa, T-ett-e0-model-rows, T-ett-gxsingular-dec25), which /ett-programme holds exclusively; planned targets whose dependencies are now all done (T-bz-c2-hilbert, T-syr-rep, T-syr-integer-bounds, T-egf-backward-policy) await promotion; T-bz-c2-lignes, -compact, -theoreme and T-egf-sampling follow in chain

## 2026-11-20 23:40 · plan · —
- why: the only ready closers were in lean-causal, which /ett-programme held exclusively; four planned targets had every dependency done
- result: 69 -> 78 targets (17 ready, 15 planned, 7 needs-ruling, 4 blocked after the master set T-egf-universality blocked on OQ-50); promoted T-bz-c2-hilbert (carries OQ-45), T-egf-backward-policy, T-syr-rep, T-syr-integer-bounds; added T-bz-c2-dedupe (master, exclusive), T-gx-troyanov-two-pi, T-gx-troyanov-polygon, T-gx-troyanov-source (archive MR1005085, check l.1930's bound), T-syr-completion, T-yamabe-kobayashi (part a), T-egf-universality, T-bbs-q1 (needs-ruling: BBS-Q1 as a gate), T-atlas-sweep-refresh; T-gx-troyanov retitled to s ≥ 4; bbs layers now depend on T-bbs-q1
- [r] findings handed to closers, not the author: Syracuse at x = 1 (lem:itemize_furthermore_itemize's second bullet, cor:bounds), −1/3 for the continuous extension, i = j in theo:rep's corollary
- gates: roadmap ✓, atlas ✓
- commits: (this one)
- wall time: 23:15–23:40 (Paris); agents: 1 (planner, alone)
- next: wave: T-egf-backward-policy, T-bz-c2-hilbert, T-gx-troyanov-two-pi, T-syr-rep, T-syr-integer-bounds (5 slots: /ett-programme has 1 lean-causal closer)

## 2026-11-21 00:25 · wave of 5 · T-egf-backward-policy, T-bz-c2-hilbert, T-gx-troyanov-two-pi, T-syr-rep, T-syr-integer-bounds
- T-gx-troyanov-two-pi: a regular point is a cone point of angle 2π (GX.IsConePoint.of_mem_reg); TroyanovTheorem ⇔ its case s ≥ 4 with every θ_i ≠ 2π; cex row stays partial; audit clean
- T-syr-integer-bounds: lem:one_has and cor:corollary_2 closed as printed; lem:itemize_furthermore_itemize and cor:bounds false as printed (x = 1, n = 0), true forms proved unmarked (OQ-54); audit minor
- T-syr-rep: theo:rep proved on RepDomain over ℤ_[2] (false as printed on −1/3's backward orbit, OQ-42 (d)); the first corollary needs integrality (OQ-42 (a): fails in ℤ × ℤ/3ℤ); the second true for i ≠ j (OQ-53); all three partial; audit minor
- T-egf-backward-policy: the backward star policy defined; theo:backward_policy false as printed in the appendix's setting (non-ergodic formal counterexamples, ergodic ones by hand), corrected forms proved (OQ-55); audit minor
- T-bz-c2-hilbert: Props. 2 and 3 proved for n ≥ 1, unmarked (OQ-45; Prop. 2's literal reading holds in every dimension, OQ-56); 5°, 6° as lemmas; audit minor
- gates: lean-gx ✓, lean-syracuse ✓, lean-egf ✓, lean-benzecri ✓, roadmap ✓, atlas ✓ (overlay refreshed for five packages), hub make -k check all green
- commits: d206dd5 dcfcf8c 5ff0a6b 7b5c4d5 56301de b2446d2 eb9357f e6fbc28 30ad559 0c4987c
- wall time: 23:42–00:25 (Paris); agents in parallel: 5 closers (+1 /ett-programme closer, shared cap 6), 5 audits; each target integrated as soon as its audit returned (its package had no other closer)
- coordination: OQ ids raced twice with /ett-programme (OQ-55, OQ-56 taken mid-wave, its next free announced each time)
- next: wave: T-bz-c2-dedupe (master, exclusive), T-yamabe-kobayashi, T-ett-port-e0-sfa (lean-causal: share per-package 3 with /ett-programme), T-gx-troyanov-polygon, T-syr-completion, T-gx-troyanov-source (master)

## 2026-11-21 01:15 · wave of 6 · T-bz-c2-dedupe, T-yamabe-kobayashi, T-gx-troyanov-polygon, T-syr-completion, T-gx-troyanov-source, T-ett-port-e0-sfa (topped up)
- T-bz-c2-dedupe (master): Mesure imports Poches and keeps its five twins as one-line derivations; no statement changed, the five rows stay closed
- T-yamabe-kobayashi: lem:kobayashi (a), its in-particular and the constant-curvature equality over the measured model with curvature (Yamabe.CurvedMetric); partial (T-yamabe-scope, OQ-44); eq:hoelder's \label numbers the false boundary line; audit minor
- T-gx-troyanov-polygon: Troyanov for every s with all angles < 2π (doubling a convex spherical s-gon; the subcritical form too); TroyanovTheorem reduced to s ≥ 4 with some angle > 2π; at s = 4 the printed condition is sufficient, not necessary; audit clean
- T-syr-completion: A₂ ≅ ℤ₂ for integral A with 2 ≠ 0 (UniformSpace.Completion); f_A extends; T_A extends only off −1/3 (false as printed); l.52 false for ℤ/2ℤ; integrality needed (ZMod 4); audit minor (the refutation now negates exactly the printed claim)
- T-ett-port-e0-sfa (topped up when /ett-programme freed lean-causal): E₀ satisfies SingularFlatAxioms with sing₀ = axis, the first witness with sing₀ ≠ ∅; verbatim port of gx (144 constants' elaborated types checked); def:singular_spacetime stays partial (OQ-34/35); audit minor
- T-gx-troyanov-source (master): not done, back to ready: ams.org answers 403 to automated fetches; needs the author's PDF of MR1005085 in papers/gx/sources/MR1005085/
- gates: lean-benzecri ✓, lean-yamabe ✓, lean-gx ✓, lean-syracuse ✓, lean-causal ✓ (223 strict modules), roadmap ✓, atlas ✓ (overlay current for all ten papers), hub make -k check all green
- commits: b587783 b4605cc d36aa9a d676822 bed88aa 76fc80e f06d72d 26bdd27 596352f e4bffd7 4d73d4f
- wall time: 00:27–01:15 (Paris); agents: 4 closers, 4 audits, 1 fetch attempt; 2 master targets
- coordination: lean-causal leased from /ett-programme for the exclusive E₀ port, its four ledgers rebuilt here; binder.toml leases narrowed for its planner
- next: the only ready closers are lean-causal's (T-ett-e0-model-rows, T-ett-gxsingular-dec25); planned targets need promotion — plan, or a lean-causal wave shared with /ett-programme

## 2026-11-21 01:50 · plan · —
- why: rule 2 (fewer than two ready closers outside lean-causal, which /ett-programme held exclusively for T-abs-hoist-cbg-cores)
- result: 78 -> 86 targets; promoted T-bz-c2-lignes (narrowed to Déf. 5, Props. 4, 6, with 7°) and T-egf-sampling (narrowed to the sampling and negative-control theorems; OQ-55 does not enter them); added T-bz-c2-pseudo-boules, T-gx-troyanov-four (s = 4 with an angle > 2π, by a spherical dart, [r]), T-gx-troyanov-reroute (master), T-syr-cycle-gcd, T-yamabe-gluing-algebra, T-egf-sampling-corollaries (planned; Pinsker is not in Mathlib), and two needs-ruling targets: T-syr-cited (named externals for theo:mr, theo:matveev, the computer check of l.201) and T-syr-empty-corollary (cor:corollary is an empty environment); T-gx-troyanov retitled to s ≥ 5 and no longer waits on the source; T-gx-troyanov-source no longer needs the author: the paper is author-hosted (sma.epfl.ch), fetchable once the server's missing DigiCert intermediate is supplied
- gates: roadmap ✓, atlas ✓
- wall time: 01:25–01:50 (Paris); agents: 1 (planner, alone)
- next: wave outside lean-causal: T-egf-sampling, T-bz-c2-lignes, T-gx-troyanov-four, T-bz-c2-pseudo-boules, T-syr-cycle-gcd, T-yamabe-gluing-algebra; master: T-gx-troyanov-source, T-gx-troyanov-reroute, T-atlas-sweep-refresh

## 2026-11-21 02:45 · wave of 6 · T-egf-sampling, T-bz-c2-lignes, T-bz-c2-pseudo-boules, T-gx-troyanov-four, T-gx-troyanov-source, T-ett-e0-model-rows (topped up)
- T-egf-sampling: def:virtual_flows, theo:sampling_theorem, theo:negative_control (+ appendix) closed and marked; the sampler constructed (Ionescu-Tulcea), sharp bound; confirmations OQ-60; audit minor
- T-bz-c2-lignes: Déf. 5, Prop. 4 for n ≥ 1 (OQ-45); Prop. 6 and 7° false as printed for a pocket with cote z ≡ 0 (checked on the scan), ≤ and z ≢ 0 forms proved (OQ-61); audit minor
- T-bz-c2-pseudo-boules: Déf. 6 closed; Prop. 5 for r > 0 (OQ-62: does « positif » mean > 0?); audit major on text (the r ≤ 0 « finding » withdrawn, round 1), AUDIT-2 minor
- T-gx-troyanov-four: Troyanov for every s = 4 datum (a spherical dart); TroyanovTheorem ⇔ its case s ≥ 5 with an angle > 2π; generic StarPolygon double; audit minor
- T-gx-troyanov-source (master): Theorem C (p. 795) transcribed from the author-hosted copy (PDF not committed); the library's subcritical form exact; l.1930's condition stronger (OQ-59)
- T-ett-e0-model-rows (topped up into lean-causal): both BTZ sentences at E₀ (marks wait on OQ-34); E₀ is causally plain, and every strongly causal SingularFlatAxioms spacetime (evidence for OQ-16); model-free theorems flagged for a hoist by /ett-programme; audit minor
- gates: lean-egf ✓, lean-benzecri ✓, lean-gx ✓, lean-causal ✓, roadmap ✓, atlas ✓, hub: papers_check all green; gate-tests red is /ett-programme's in-flight ladder (its lease)
- commits: 8eb3c59 438946d b57e0e6 a66988d 62cf1b9 c54508f 316d051 ebde3f7 942f470 b94633f (+ this)
- wall time: 01:55–02:45 (Paris); agents: 5 closers, 7 audits (1 re-audit), 1 fix round, 1 fetch attempt; shared cap briefly at 7 (/ett-programme's two non-Lean agents)
- new OQ: 59 (Troyanov's condition of record), 60 (EGF sampling confirmations), 61 (Benzécri cote z ≡ 0), 62 (« positif »)
- next: lean-causal goes back to /ett-programme's T-abs-hoist-time-function, then T-ett-gxsingular-dec25 (exclusive); outside lean-causal: T-syr-cycle-gcd, T-yamabe-gluing-algebra, T-gx-troyanov-reroute (master), T-atlas-sweep-refresh (master)

## 2026-11-21 04:05 · wave of 5 · T-syr-cycle-gcd, T-yamabe-gluing-algebra, T-gx-troyanov-reroute, T-atlas-sweep-refresh, T-ett-gxsingular-dec25 (topped up)
- T-syr-cycle-gcd: § 2's three rows proved in true forms, printed forms refuted in Lean (the GCD only up to sign; ν₂ conjunct false even with the minimal period; the literal « (x)_{n∈ℕ} » degenerate); the ν₃ conjunct favours the printed A_u^n against OQ-43's alternative; OQ-63; audit clean
- T-yamabe-gluing-algebra: lem:gluing-estimate's chain and thm:upper-bound's τ → 0 limit as lemmas over the model, the cited inputs carried; finding l.724 (R_g ≤ 0 does not follow from prop:nonpositive; closed via lem:positivity); audit minor; tool gap: texgraph does not link « Proof of Theorem~\ref{…} »
- T-gx-troyanov-reroute (master): the scaffold's GX.troyanovTheorem carries a sorry only for s ≥ 5 with an angle above 2π
- T-ett-gxsingular-dec25 (topped up into lean-causal, exclusive): gx's a.e. atlases ported verbatim (281 constants checked twice); prop:GX_sing_espace_temps_topo under DEC-25 needs the added (b′), shown necessary; rem:hypotheses_proposition_prop_gx reduced to non-regular points; OQ-64; audit minor
- T-atlas-sweep-refresh (master): sweep counts from fresh check logs of all six packages; overlay current for all ten papers
- gates: lean-syracuse ✓, lean-yamabe ✓, lean-gx ✓, lean-causal ✓ (232 strict modules), lean-benzecri ✓, lean-egf ✓, roadmap ✓, atlas ✓, hub make -k check all green
- commits: e113f97 244f341 13ff8f0 3cd2d78 1c83dfc 7aa1e47 933a95d 8b08793 d1cfe91 00d3204
- wall time: 02:48–04:05 (Paris); agents: 3 closers, 3 audits
- new OQ: 63 (Syracuse § 2 readings), 64 (DEC-25's (b′))
- next: plan (rule 2: no ready closer outside lean-causal, where /ett-programme runs 3 closers); candidates: T-bz-c2-compact (its dependency done), the texgraph « Theorem~\ref » proof-title gap, T-egf-sampling-corollaries (Pinsker), Troyanov s ≥ 5

## 2026-11-21 04:30 · plan · —
- why: rule 2 (no ready closer outside lean-causal, where /ett-programme runs three closers)
- result: 86 -> 94 targets (10 ready, 13 planned, 10 needs-ruling, 5 blocked); promoted T-bz-c2-compact (OQ-61 does not reach Prop. 7), T-bz-c2-hemisphere (needs only IsDeveloping.existsUnique_smul_eq, not the Theorem), T-egf-sampling-corollaries (Pinsker copied from GFNBounds' ILBoundFull, same mathlib pin, no require); added T-syr-upper-bounds (§ 3's algebraic rows), T-texgraph-proof-titles (master: five titled proofs given to the wrong row in yamabe and gx), T-bz-c2-prop2-literal, T-bz-c2-dedupe-majore (master, exclusive), T-bz-c2-cas-affin, T-bz-c2-developpement, T-bz-c2-theoreme-affine (planned), and T-yamabe-lower-bound (needs-ruling: thm:lower-bound is proved only in the companion paper); T-gx-troyanov's s ≥ 5 route analysed ([r] numerics; a fan of triangles), still planned
- rulings that would unblock the most (planner): BBS-Q1 (71 rows), T-yamabe-scope, OQ-45 (≈5 Benzécri marks, no Lean change), T-syr-cited, then OQ-38 (a), OQ-37, OQ-59
- gates: roadmap ✓, atlas ✓
- wall time: 04:10–04:30 (Paris); agents: 1 (planner, alone)
- next: wave: T-texgraph-proof-titles (master), T-bz-c2-compact, T-egf-sampling-corollaries (2 closers while /ett-programme runs 4 agents)

## 2026-11-21 05:15 · wave of 3 · T-texgraph-proof-titles, T-bz-c2-compact, T-egf-sampling-corollaries
- T-texgraph-proof-titles (master): texgraph links « Proof of Theorem~\ref », « of Kind \ref » and lone-\ref titles; five proofs reattached (yamabe l.640, 723, 731; gx l.756, 2068); ledger check refuses a title naming no statement (fixture, tests); only yamabe and gx ledgers changed; curation for cor:negative (joint proof), lem:spread_top (its proof after a remark), thm:lower-bound (companion paper)
- T-bz-c2-compact: Prop. 7 and its corollary closed in every dimension (independent of OQ-45 and OQ-61); not vacuous (the audit's ℝⁿ example); audit minor
- T-egf-sampling-corollaries: cor:sampling_error_control closed (on OQ-60); cor:pinsker_negative_control false as printed (δf_init's sign), corrected forms proved, Pinsker ported verbatim with Mathlib's klDiv; OQ-66; audit minor
- gates: lean-benzecri ✓, lean-egf ✓, roadmap ✓, atlas ✓, hub: papers_check all green; gate-tests red is /ett-programme's in-flight ladder (its lease)
- commits: d0488e5 (plan) e9925bb c65e6f0 5c5e6c6 8b6e305 58fdb39 (+ this)
- wall time: 04:35–05:15 (Paris); agents: 2 closers, 2 audits (while /ett-programme ran 3–4 agents)
- new OQ: 66 (the Pinsker δ sign)
- next: wave outside lean-causal: T-bz-c2-hemisphere, T-syr-upper-bounds, T-bz-c2-prop2-literal; master T-bz-c2-dedupe-majore (exclusive, when lean-benzecri is idle)

## 2026-11-21 06:03 · wave of 3 · T-bz-c2-hemisphere, T-bz-c2-prop2-literal, T-syr-upper-bounds
- T-bz-c2-hemisphere: Ch. 2 § 3 Prop. 2 closed as printed, every dimension (« variété » read Hausdorff, DEC-122); label marked; the printed 3° needs a triangle inequality for l_W (supplied); audit minor
- T-bz-c2-prop2-literal: Ch. 2 § 2 Prop. 2 proved under the literal reading, every dimension, with Printed ↔ Literal ∧ 0 < n; unmarked on OQ-56, and either ruling marks it with no Lean change; audit minor
- T-syr-upper-bounds: the four § 3 rows Lean-stated, partial, unmarked; l.277 false for both readings of OQ-43 (one exponent term too many), lem:syracuse_cycle's implication true as printed, the « m = … » clause and the corollary with m = 2^{p_n} − 3^n refuted, « intertwined » not needed; audit clean
- gates: lean-benzecri ✓, lean-syracuse ✓, roadmap ✓, atlas ✓, hub: papers_check all green; gate-tests red is /ett-programme's uncommitted programme/ladder.toml (the committed ladder matches the shipped Rules/Test.lean)
- commits: 3123eab 5232355 6e30171 0fe82db f921030 (+ this)
- wall time: 05:16–06:03 (Paris); agents: 3 closers, 3 audits (while /ett-programme ran a keeper and 2 lean-causal closers)
- new OQ: 68 (a)–(d) (Syracuse § 3 readings)
- next: plan (rule 2: no ready closer; only the master T-bz-c2-dedupe-majore is dispatchable)

## 2026-11-21 06:18 · plan · —
- why: rule 2 (no ready closer after wave 11)
- result: 94 -> 96 targets (7 ready, 11 planned, 10 needs-ruling, 5 blocked); promoted T-bz-c2-cas-affin and T-bz-c2-developpement (T-bz-c2-compact done; neither depends on OQ-45 or OQ-61); added T-syr-steiner (theo:steiner_2) and T-syr-two-descents (theo:syracuse_cycle), the paper's steps with the cited inputs as hypotheses, false over ℤ as printed at the cycles (−5, −7) and (−17) [planner, to be confirmed in Lean]; T-gx-troyanov stays planned: from s = 5 an angle ≥ 4π defeats the polygon double and the fan (θ = (5π, 3π/4, π/10, π/10, π/10), checked numerically), a case split into θ_max ≥ 4π and < 4π
- rulings that would unblock the most (planner): BBS-Q1 (71 rows), T-syr-cited (8), OQ-42 (8), T-yamabe-scope with OQ-44 (≈10), OQ-63 and OQ-43 (6 each), OQ-68 (6), OQ-45 (5)
- gates: roadmap ✓, atlas ✓ (lean-causal overlay flagged stale by /ett-programme's scaffold builds; no lean-causal commit since 1f82940)
- wall time: 06:05–06:18 (Paris); agents: 1 (planner, alone)
- next: wave: T-bz-c2-cas-affin, T-bz-c2-developpement, T-syr-steiner, T-syr-two-descents (4 closers, 2 per package)

## 2026-11-21 07:22 · wave of 4 · T-bz-c2-cas-affin, T-bz-c2-developpement, T-syr-steiner, T-syr-two-descents
- T-bz-c2-cas-affin: closed 2/2 labels: the Remark before Prop. 7′ and Prop. 7′ as printed, every dimension, both marked; « connexe » settled by Ch. 1 Déf. 12 (no OQ); audit minor
- T-bz-c2-developpement: partial: the Theorem's 1° in component form, every dimension; the printed full form ⇔ D ∩ φ̃(V) connected, open for a non-constant cote (OQ-71); unmarked (assembled by T-bz-c2-theoreme); audit minor
- T-syr-steiner: partial: false over ℤ per period ((−5, −7)); exact reduction ⇔ theo:steiner; kernel check for periods ≤ 100; the planner's (a)–(c) confirmed; audit minor
- T-syr-two-descents: partial: false over ℤ (−17); key identity and bound in every configuration, the draft's unfinished case k₂ = k₁ + 1 included; the positive statement from two explicit cited hypotheses; audit minor
- gates: lean-benzecri ✓, lean-syracuse ✓, roadmap ✓, atlas ✓ (lean-causal overlay left at its committed edges: /ett-programme's wave 13 was mid-integration), hub: all gates green
- commits: 01e70c4 dc5b6dc 86eb4ac 64f197e 884dbd2 2eda361 (+ this)
- wall time: 06:21–07:22 (Paris); agents: 4 closers, 4 audits (with /ett-programme's 2 lean-causal closers, cap 6)
- new OQ: 71 (Benzécri 1°c, full or component form), 72 (Syracuse § 3 readings of theo:steiner_2 and theo:syracuse_cycle)
- next: plan (rule 2: no ready closer; only the master T-bz-c2-dedupe-majore). The planner also adds a master target for tools/ledger.py decl_line (it matches the last name component only; agreed with /ett-programme)

## 2026-11-21 07:44 · plan · —
- why: rule 2 (no ready closer after wave 12)
- result: 96 -> 102 targets (10 ready, 10 planned, 10 needs-ruling, 5 blocked); promoted T-bz-c2-theoreme (2°–4° and the assembly, independent of OQ-71; the « demi-droite » fact is to be proved, [r] route via IsCoqueProj.isCoqueStricte_iff); added T-bz-c2-premier-affine (the affine 1°; T-bz-c2-theoreme-affine re-scoped onto it), T-syr-no-circuit (theo:exists_no_circuit_other's own steps), T-syr-cited-steps (the own steps of cor:property_defined_cycles_gcd and prop:proposition, cited inputs as hypotheses), T-yamabe-negative (cor:negative over the measured model), T-ledger-decl-fullname (master: tools/ledger.py decl_line matches the last name component only; two false resolutions measured, ett lem:corresponding_K and benzecri bzdef:c1s1d8_partie_convexe, both confirmed by the master), T-ledger-stale-blockers (master: 17 ETT rows blocked by the done T-ett-port-e0)
- rulings that would unblock the most (planner): BBS-Q1 (63 rows), OQ-63 with OQ-68 and OQ-43 (8), OQ-42 (7), T-syr-cited (up to 7), OQ-45 (5), T-yamabe-scope with OQ-44 (5–7), OQ-71 (the Benzécri headline, 3 with its affine twin and result B)
- gates: roadmap ✓, atlas ✓
- wall time: 07:25–07:44 (Paris); agents: 1 (planner, alone)
- next: wave of 6: T-ledger-decl-fullname (master, after /ett-programme is told), T-bz-c2-theoreme, T-bz-c2-premier-affine, T-syr-no-circuit, T-syr-cited-steps, T-yamabe-negative

## 2026-11-21 08:45 · wave of 7 · T-bz-c2-theoreme, T-bz-c2-premier-affine, T-syr-no-circuit, T-syr-cited-steps, T-yamabe-negative, T-ledger-decl-fullname, T-bz-c2-dedupe-majore
- T-bz-c2-theoreme: 2°–4° proved (every dimension), the demi-droite lemma (new), the Theorem assembled in both forms; the row is closed up to OQ-71 (component form marks with no Lean change); independent of OQ-45; audit minor
- T-bz-c2-premier-affine: the affine 1°, generic in (G, X) (PremierGX); full form ⇔ connectedness, proved for z ≡ 0, star-shaped, n ≤ 1; OQ-75 (affine twin of OQ-71); audit minor
- T-syr-no-circuit: theo:exists_no_circuit_other's steps in true form; period bound for ε > log₃(3/2) under Matveev; the statement not proved (the draft stops at l.244); audit major (a tautological conditional, ∃ B after K), fixed in one round, AUDIT-2 clean; OQ-76
- T-syr-cited-steps: cor:property_defined_cycles_gcd and prop:proposition from the cited inputs as hypotheses; prop:proposition unconditional for x < 0; one Matveev Prop shared with NoCircuit (bridge lemma); audit minor
- T-yamabe-negative: cor:negative and prop:nonpositive's second sentence over the measured model; finding: § 6 never requires n ≥ 1 (OQ-74); audit minor
- T-ledger-decl-fullname (master): ledger check resolves decls by full Lean name; two false resolutions curated (ett by /ett-programme, benzecri here); fixture breakage 5, unit test
- T-bz-c2-dedupe-majore (master): one copy of « majorised by k ⟺ pseudo-length < k », in Mesure.lean
- gates: lean-benzecri ✓, lean-syracuse ✓, lean-yamabe ✓, roadmap ✓, atlas ✓ (lean-causal edges left at their committed state: /ett-programme's wave 15 in flight), hub: all gates green; selftest and unit suite (168) green after the ledger fix
- commits: 7314b34 cfcdb0d fc07e4f 4897d39 5b7ec9e f9b776b 1fd5770 1242ddb cecabab 664c5a3 16514da (+ this)
- wall time: 07:47–08:45 (Paris); agents: 5 closers, 6 audits, 1 fix round (shared cap 6 with /ett-programme)
- new OQ: 74 (Yamabe n ≥ 1), 75 (Benzécri affine twin of OQ-71), 76 (Syracuse « the known ones », η, « ≪ »)
- next: plan (rule 2: no ready closer; only the master T-ledger-stale-blockers, which needs papers/ett with /ett-programme). For the planner: merge exists_isCoqueStricteAff_demiDroite_ne_univ into Poches; T-bz-c2-theoreme-affine is unblocked (premier-affine done)

## 2026-11-21 08:51 · wave of 1 · T-ledger-stale-blockers
- T-ledger-stale-blockers (master): 17 ETT rows re-pointed from the done T-ett-port-e0 to their current blockers; roadmap.py check gains stale_blockers (a ledger row's blocked_on naming a done or dropped target of either roadmap fails), shown to bite on the old ledger (17), with a test case; under brief papers/ett leases, agreed with /ett-programme
- gates: roadmap ✓ (both roadmaps), ledger ett ✓, atlas ✓, selftest ✓; unit suite: one red, LadderEmit, from /ett-programme's uncommitted programme/ladder.toml (its keeper is running; the committed ladder matches the shipped Rules/Test.lean)
- commits: 1ac093f (+ this)
- wall time: 08:50–08:51 (Paris); agents: none (master)
- next: plan (rule 2: no ready closer)

## 2026-11-21 09:09 · plan · —
- why: rule 2 (the wave was empty after T-ledger-stale-blockers)
- result: 102 -> 106 targets (6 ready, 9 planned, 11 needs-ruling, 5 blocked): promoted T-bz-c2-theoreme-affine (the affine 2°–4°; at graduation its row's blocked_on goes to OQ-75 alone); added T-bz-result-b-proj (result B without the affine half of sentence 1, Applications/TheoremB.lean, unmarked), T-bz-c2-premier-full-proj (the projective full form of 1°c for n ≤ 1, star-shaped φ̃(V) ∩ H̊ and shells: narrows OQ-71), T-bz-c2-dedupe-demidroite (master, exclusive: one copy of the demi-droite witness), T-bz-chapter3 (needs-ruling: transcribe Benzécri Ch. 3 next?); T-bz-result-b re-scoped (the affine half and the mark; may need only OQ-45 (a), to be checked); T-ett-singular-instance stays planned (hreg assumed; the existence half needs OQ-64's (b′); a split to coordinate with /ett-programme)
- outside lean-benzecri nothing is closable without a ruling (Syracuse § 1–3 on OQ-42/43/54/63/68/72/76 and T-syr-cited; EGF on OQ-48/49/50/55/66 and T-egf-families; Yamabe on T-yamabe-scope, OQ-44; gx's C rows on DEC-27; bbs on BBS-Q1)
- rulings that would unblock the most (planner): BBS-Q1 (63 rows), OQ-42 (7), OQ-45 (a) (4, no Lean change), T-yamabe-scope with OQ-44 (7), OQ-63 (11 named, 2 alone), OQ-71 (component form marks bzthm:c2s3t1 with no Lean change), OQ-75, OQ-76, OQ-64; new question: T-bz-chapter3
- gates: roadmap ✓, atlas ✓
- wall time: 08:53–09:09 (Paris); agents: 1 (planner, alone)
- next: wave of 3 in lean-benzecri: T-bz-c2-theoreme-affine, T-bz-result-b-proj, T-bz-c2-premier-full-proj

## 2026-11-21 09:52 · wave of 3 · T-bz-c2-theoreme-affine, T-bz-result-b-proj, T-bz-c2-premier-full-proj
- T-bz-c2-theoreme-affine: the affine 2°–4° and the assembly, every dimension; closed up to OQ-75 (component form marks with no Lean change); full form for every affine shell; audit minor
- T-bz-result-b-proj: result B for the universal cover, all but the affine half of sentence 1; sentence 3 false at n = 0 (OQ-45 (a)); proof-term check: the mark needs neither OQ-71 nor OQ-75, only OQ-45 (a) and the affine half; Hopf-circle witness; audit minor
- T-bz-c2-premier-full-proj: the projective full form for every shell and, since there every pocket is a shell, every pocket when n ≤ 1 (the Theorem as printed for n ≤ 1); the open case is exactly ConnexeOuvertPrinted (non-shell, P ≠ V, n ≥ 2): OQ-79; audit minor
- gates: lean-benzecri ✓, roadmap ✓, atlas ✓ (all overlays current, lean-causal facts refreshed to c4e9d26), hub: all gates green
- commits: 3eb3108 08160b0 5c102ef afd3092 (+ this)
- wall time: 09:11–09:52 (Paris); agents: 3 closers, 3 audits (with /ett-programme's 3, cap 6)
- new OQ: 79 (what OQ-71 and OQ-75 now leave open)
- next: T-bz-c2-dedupe-demidroite (master, exclusive; three callers noted), then plan (rule 2); planner notes: split T-ett-singular-instance (atlas-owned, agreed with /ett-programme); T-bz-result-b (the affine half) is now unblocked

## 2026-11-21 10:18 · plan + T-bz-c2-dedupe-demidroite
- plan (rule 2): 106 -> 114 targets (8 ready); promoted T-bz-result-b (the affine half of sentence 1 and the mark; waits on OQ-45 (a), and on OQ-75/79 only if the affine half uses 1°'s second sentence: to check on the proof terms); split T-ett-singular-instance (atlas-owned, agreed with /ett-programme): hreg is a missing construction, not a ruling, and (b′) can be proved at the models → T-ett-massa-dec25, T-ett-ealpha-sectors, T-ett-e0-gx-structure (ready), T-ett-ealpha-gx-structure, T-ett-e-models-bprime, T-ett-singular-sfa (planned); added T-ett-model-rows-e0 (five bucket-D ETT rows whose model exists since 0fe9136) and T-ett-curation-model-blockers (master: six blocked_on texts naming as missing a layer that exists)
- T-bz-c2-dedupe-demidroite (master, run beside the planner, Lean only): one construction of the strict shell ]0, 1[ ⊂ ]0, ∞[ (Poches.exists_isCoqueStricteAff_demiDroite_and_ne_univ), both lemmas now its halves, statements and callers unchanged
- gates: lean-benzecri ✓, roadmap ✓, atlas ✓, hub: all gates green
- commits: 7ea17c9 3102db7 (+ this)
- wall time: 09:55–10:18 (Paris); agents: 1 (planner)
- next: wave in lean-causal (T-ett-massa-dec25, T-ett-ealpha-sectors, T-ett-e0-gx-structure; coordinate the package with /ett-programme: its T-loc-ealpha-tidy lease on EAlphaCauchy.lean, Static.lean), T-bz-result-b in lean-benzecri, master T-ett-curation-model-blockers (papers/ett lease)

## 2026-11-21 10:46 · wave of 2 · T-bz-result-b, T-ett-curation-model-blockers
- T-bz-result-b: result B assembled (Benzecri.theoremB beside theoremA; ResultBPrinted, resultBPrinted_iff ↔ 0 < n); the affine half of sentence 1; proof-term walk clean (67 names), so bzthm:intro_B is closed up to OQ-45 (a) alone; audit minor
- T-ett-curation-model-blockers (master): six ETT blocked_on fields re-pointed from layers that exist (E₀, E0.singularFlatAxioms; three of them my own wording from 1ac093f) to SingularFlatAxioms for every E≥0-manifold (T-ett-singular-sfa) and their named blockers; pushed before /ett-programme's integration
- gates: lean-benzecri ✓, roadmap ✓ (both), ledger ett ✓, atlas ✓, hub: all gates green
- commits: a8e2f66 60ddfc9 3a8b8c0 (+ this)
- wall time: 10:21–10:46 (Paris); agents: 1 closer, 1 audit (lean-causal held by /ett-programme's wave 16)
- next: wave in lean-causal when /ett-programme frees it (T-ett-massa-dec25, T-ett-ealpha-sectors, T-ett-e0-gx-structure; then T-ett-model-rows-e0); outside lean-causal nothing is ready

## 2026-11-21 11:47 · wave of 3 · T-ett-massa-dec25, T-ett-ealpha-sectors, T-ett-e0-gx-structure
- T-ett-massa-dec25: cor:massA_cac, cor:pushup_sing and the uniqueness of the natural causality over DEC-25 atlases with neither hreg nor (b′) (checked on the proof terms); existence ⇔ (b′) given hreg; the E≥0 models' cac and push-up discharged (E₀ included); audit minor
- T-ett-ealpha-sectors: the regular charts of E_κ (κ > 0) as chart isomorphisms (discs in flat sectors, rotations as transitions), hreg discharged, the first massA_positive witness charted into an E_κ; the planner's [r] sector bound refuted (fromPlane_wide_not_isometric); a shadowing name renamed at graduation; audit minor
- T-ett-e0-gx-structure: E₀ as a singular (Isom, E^{1,2})-manifold (E0GX.singularGX, Reg = E₀ ∖ axis by the parabolic holonomy), hreg at κ = 0, the model-free lemma corrected (the roadmap's wording refuted on ℂ); audit minor
- gates: lean-causal ✓ (announced to /ett-programme, which held its ladder build), roadmap ✓ (both), ledgers ett/barbot/sbierski-mghd/ers-predictability ✓, atlas ✓ (lean-causal facts at fa2d000, clean); hub: papers-check papers/egf and gate-tests red from the egf loop's uncommitted lean-egf and curation edits (its lease), nothing of this wave
- commits: cf6dca6 03d7f18 fa2d000 f5f613a (+ this)
- wall time: 10:4x–11:47 (Paris); agents: 3 closers, 3 audits
- new OQ: 82 (Isom(𝔼^{1,2}): SO₀ or O↑)
- next: plan (rule 2); planner notes: T-ett-ealpha-gx-structure is unblocked (hoist the model-free lemma first; use the _of_agreeOn form at α = 2π), T-ett-model-rows-e0 ready, T-ett-e-models-bprime to scope

## 2026-11-21 12:10 · plan · —
- why: rule 2 (one ready closer after wave 16)
- DEC-141 (2026-11-21): EGF is handed to /egf-programme; this loop leaves T-egf-families, T-egf-universality and OQ-50 to its handover target (it removes the two blocks itself, between our iterations)
- result: 114 -> 119 targets (5 ready); added T-ett-maxatlas-hoist (master: the model-free lemma and its counterexample into an ETT-layer module), T-ett-bprime-e0 ((b′) at E₀ singular sources, gx's e0_localUnique_sing route), T-ett-bprime-ealpha, T-ett-massa-models-instance (the missing MassAModel witness), T-ett-sfa-local (split from T-ett-singular-sfa); re-scoped T-ett-ealpha-gx-structure (κ = 2π via _of_agreeOn; κ = 2πn, n ≥ 2), T-ett-e-models-bprime, T-ett-singular-instance, T-ett-singular-sfa
- outside lean-causal nothing is closable without a ruling
- rulings that would unblock the most (planner): OQ-82 (5 ETT rows), BBS-Q1 (63), OQ-18 (6), OQ-34/35, OQ-64, T-yamabe-scope with OQ-44, OQ-63 / OQ-42, OQ-45 (a)
- gates: roadmap ✓, atlas ✓
- wall time: 11:49–12:10 (Paris); agents: 1 (planner)
- next: wave in lean-causal when /ett-programme frees it (T-ett-maxatlas-hoist, T-ett-bprime-e0, T-ett-model-rows-e0)

## 2026-11-21 13:38 · wave of 3 · T-ett-maxatlas-hoist, T-ett-bprime-e0, T-ett-model-rows-e0
- T-ett-maxatlas-hoist (master): the model-free lemma chartIso_of_mem_maximalAEAtlas_of_agreeOn, its corollaries and its counterexample hoisted out of Causal.Port.E0GXStructure into the ETT-layer Causal/MaximalAEAtlasIso.lean (deprecated aliases kept in E0GX)
- T-ett-bprime-e0: (b′) at E₀ → E₀ for every a.e. isomorphism chart (chartIso_of_isAEChart), BTZ_1's prop:isom at α = β = 0 in local form, by its own route over E0GX's sector charts (no covering space); E₀-manifolds carry a unique natural causality with no model hypothesis left (existsUnique_causality_e0); findings: BTZ_1 l.459's « timelike » step has no α = 0 analogue as written (null axis; the paper's own h_ℓ, l.369/l.442, and l.370 repair it), the reflection witnesses OQ-82, the planner's [r] was incomplete (k = μ; injectivity needed); audit minor
- T-ett-model-rows-e0: the five model rows for every κ ≥ 0 at the ported E₀ (cor:model_minimal, rem:pushup, lem:IJ_calc, lem:densite_modele (a)–(c), rem:galileo's model sentence), unmarked on OQ-34/35; findings: rem:pushup's first sentence false at κ = 0 too; densite's cited closure-of-interior fact false for J⁻ at BTZ points (contradicts l.1347), filed with Z^∓ (l.1482) and l.1488–1491 as one proof-level repair; audit minor (the closer ran its own lake build, harmless)
- curation: prop:GH_fortement_causal and prop:GH_Jferme cite /ett-programme's sharpness witnesses (loopFan_separates, fork_separates)
- gates: lean-causal ✓ (announced to /ett-programme), roadmap ✓, ledgers ett/barbot/sbierski-mghd/ers-predictability ✓, atlas ✓ (lean-causal facts at ebfa521, clean); hub: papers-check papers/egf and gate-tests red from the egf loop's uncommitted lean-egf scaffold (its lease), nothing of this wave
- commits: 3263c8f 673479e 0dffb9d ebfa521 c718fb8 (+ this)
- wall time: 12:37–13:38 (Paris); agents: 2 closers, 2 audits
- new OQ: none (OQ-83 went to /egf-programme; next free OQ-84); lean-causal kb 0116–0123
- next: plan (rule 2: no ready closer); lean-causal is held by /ett-programme's wave 20 (3 closers)

## 2026-11-21 14:11 · plan · —
- why: rule 2 (no ready closer after wave 17)
- result: 119 -> 123 targets. Promoted T-ett-ealpha-gx-structure (its dependencies done; names refreshed after the hoist; route notes: polar sector charts reach the line, BPrimeE0's slit-box scheme as a second route). Added T-ett-sfa-local-e0 (the E₀ half of T-ett-sfa-local: model-free transfer through isomorphic charts, then every E₀-manifold), T-ett-measures-e0 (λ₃ + λ₁ admissible at E₀: the first measure witnesses with sing₀ ≠ ∅; route [r]), T-ett-measures-ealpha (same label, the wave after) and master T-ett-curation-e0-blockers (eight stale ETT blocked_on fields)
- re-scoped: T-ett-bprime-ealpha's evidence corrected the way the E₀ [r] was (the timelike stabiliser has no boost; k = 1 needs injectivity; κ = 2π a trivial special case; OQ-82 reflections at κ > 0 too); T-ett-e-models-bprime records what (b′) still lacks; T-ett-sfa-local now depends on its E₀ half
- outside lean-causal nothing is closable without a ruling; the rulings that would unblock the most: BBS-Q1 (63 bbs rows), T-syr-cited, T-yamabe-scope with OQ-44, OQ-45 (a); inside ETT the marks wait on OQ-34 (11 rows), OQ-35 (9), OQ-18 (6), OQ-64 (5), OQ-82 (5)
- ids: OQ-84 and OQ-85 went to /egf-programme (a664a93); next free OQ-86
- gates: roadmap ✓, atlas ✓ (lean-causal overlay stale while /ett-programme integrates its wave 20; refreshed at the next clean tree)
- wall time: 13:50–14:11 (Paris); agents: 1 (planner)
- next: wave of T-ett-curation-e0-blockers (master, now) and, when /ett-programme frees lean-causal, T-ett-ealpha-gx-structure, T-ett-sfa-local-e0, T-ett-measures-e0

## 2026-11-21 15:00 · wave of 3 · T-ett-curation-e0-blockers, T-ett-ealpha-gx-structure, T-ett-sfa-local-e0
- T-ett-curation-e0-blockers (master): eight ETT blocked_on fields re-pointed from layers that exist (Galileo and Minkowski; « the model spaces of Section 3 »; « the model facts (SingularFlatAxioms) ») to what is missing (Lorentzian manifolds; prop:K_calcul's blocker; SingularFlatAxioms for every E≥0-manifold), each with OQ-34/35; pushed mid-wave
- T-ett-ealpha-gx-structure: closed in full, no remainder: E_κ (κ > 0) as a singular (Isom, E^{1,2})-manifold (singularGX κ), Sing = the line for κ ≠ 2π and ∅ at 2π, hreg at every κ; the continuation lemma (EAlphaContinuation) gives κ = 2π with no case split; findings: l.1332 « for α ≠ 2π » (the paper reads E_{2π} as regular itself), the cone singularity at 2πn seen only by injectivity; the planner's [r] (b) was wrong (disc charts on a small circle suffice); audit minor
- T-ett-sfa-local-e0: SingularFlatAxioms' chartwise fields at every E₀-manifold (rem:btz_pas_tarentin both halves, rem:sing_tarentin), a model-free ETT-layer transfer (SFATransfer); singularFlatAxioms_iff leaves the three BTZ fields of T-ett-singular-sfa; causallyPlain (evidence for OQ-16); finding (proof-level): « BTZ ∉ Z⁻ » is not a chart fact, it uses absolute minimality (OQ-18); audit minor (finding narrowed; second countability read under DEC-25 / RamcovGX.tex:474, no OQ)
- gates: lean-causal ✓ (announced to /ett-programme), roadmap ✓, ledgers ett/barbot/sbierski-mghd/ers-predictability ✓, atlas ✓ (lean-causal edges not refreshed: the tree carries /ett-programme's scaffold); hub: papers-check papers/egf, gate-tests (test_corrections, test_no_model_in_gates) red from the egf loop's uncommitted corrections.toml and lean-egf scaffold (its lease), nothing of this wave
- commits: 605ddc1 245a447 5bcad0b bae0342 (+ this)
- wall time: 14:17–15:00 (Paris); agents: 2 closers, 2 audits
- new OQ: none (next free OQ-86); lean-causal kb 0133–0141
- for the next planner: T-ett-bprime-ealpha can reuse exists_smul_devPt_of_ringBox, but its box form needs one map into E^{1,2} on all the boxes, which a chart into E_κ′ does not give directly (audit caution)
- next: plan (rule 2: only T-ett-measures-e0 is ready)

## 2026-11-21 15:57 · wave of 1 · T-ett-measures-e0
- T-ett-measures-e0: admissible measures at E₀, the first ModelMeasures with a BTZ point (E0.modelMeasures). The proof's sentence l.1737–1741 holds as printed: λ₃ in the future, λ₃ + λ₁ in the past, each failing exactly one of properties 1., 3., 4. on the other side; every finite measure in the class is admissible. The three rows are instantiated at E₀ (E0.mesure_admissible, E0.geroch_hypotheses, E0.mesure_unilaterale + sharp), with the paper's local form paper_measures_local. Every step of the planner's [r] route checked out. Finding (proof-level): l.1742–1743's restriction_convexe carries property 4 to U_p, not bare property 3; the paper's measures satisfy property 3 through its local form (pos_past_inter / pos_future_inter). Audit minor.
- gates: lean-causal ✓ (re-run after /ett-programme's 7923138 changed Causal.lean meanwhile), roadmap ✓, ledgers ett/barbot/sbierski-mghd/ers-predictability ✓, atlas ✓ (lean-causal facts at 6cf97e4, clean; edges refreshed), hub: no new red
- commits: 6cf97e4 341e642 (+ this)
- wall time: 15:05–15:57 (Paris); agents: 1 closer, 1 audit (T-ett-measures-ealpha shares its label, so it runs next)
- new OQ: none (the λ₃/λ₁ reading is settled by the class lemmas; next free OQ-86); lean-causal kb 0146–0150
- for the next planner: four strict docstrings were already stale before this target and are now plainly so (BTZPoints.lean:88–91, SingularGeroch.lean:107–108, SingularFlat.lean:122–126, MeasureRemarks.lean:309: « no model with sing₀ ≠ ∅ »), a tidy target; the auditor's unchecked observation that the assembly at every E≥0-manifold may need the chart image of U_p causally convex in the model
- next: plan (rule 2: T-ett-measures-ealpha is the only ready closer)

## 2026-11-21 17:50 · plan · —
- why: rule 2 (T-ett-measures-ealpha the only ready closer after wave 19); the planner was cut off once by the account's weekly API limit (no edit made), then resumed and finished
- result: 123 -> 126 targets. Promoted T-ett-massa-models-instance (dependencies done; the family equal to E0GX.singularGX at none by rfl; (b′) at regular sources for every pair) and T-ett-bprime-ealpha (re-scoped after the audit caution: the ring-box form does not apply to a chart into E_κ′; route: BPrimeE0's slit-box scheme with the timelike-line stabiliser; label moved to defi:causal_Ealpha). Re-scoped T-ett-measures-ealpha (restriction through the local form of property 3, Measure.toFinite), T-ett-e-models-bprime (only singular sources left; cross-type case [r] by holonomy traces), T-ett-sfa-local, T-ett-singular-sfa, T-ett-cbg-typeagreement (waits for /ett-programme's T-loc-cbg-curves-default in Causal/CBG/Geometry.lean). Added T-ett-sfa-btz-e0 (planned: the three BTZ fields at E₀-manifolds; the line field is the hard step), T-ett-measures-manifolds (planned: ModelMeasures at every strongly causal E≥0-manifold) and master T-ett-docstrings-sing0 (ready, exclusive: five stale strict docstrings; only when no closer is in lean-causal)
- outside lean-causal nothing is closable without a ruling; most unblocking: BBS-Q1 (63 rows), OQ-63 (11), T-yamabe-scope with OQ-44 (7), OQ-42 (7), OQ-45 (a) (6); inside ETT the marks wait on OQ-34 (22), OQ-35 (20), OQ-18 (7), OQ-82 (7), OQ-64 (5)
- /ett-programme stopped its loop on the weekly API limit (resets 2026-11-27 09:00 UTC), released its leases, and holds no lean-causal file; next free OQ-87, lean-causal kb 0151
- gates: roadmap ✓, atlas ✓
- wall time: 16:02–17:50 (Paris, including the interruption); agents: 1 (planner)
- next: wave of T-ett-massa-models-instance, T-ett-bprime-ealpha, T-ett-measures-ealpha (lean-causal is free), if the API limit lets agents run

## 2026-11-21 18:49 · wave of 3 · T-ett-massa-models-instance, T-ett-bprime-ealpha, T-ett-measures-ealpha
- T-ett-massa-models-instance: the E≥0 models as one family (global instance massAModelSingularGX, rfl to E0GX.singularGX / EAlphaGX.singularGXFamily; the audit found it safe), hreg at every model, (b′) at regular sources and between E₀ and every E_κ (notMem_axis_of_isAEChart, by causality, no holonomy: beyond its scope), the reduction hiso_massAModel_of_sing, E₀-manifolds over the whole family with no hypothesis left; audit minor (« what existence owes is prop:isom » reworded: implied by, not equivalent to)
- T-ett-bprime-ealpha: BTZ_1's prop:isom for α, β > 0 in local form (prop_isom_local: κ′ = κ, a rotation after a time translation near the line), (b′) at every E_κ (chartIso_of_isAEChart, hiso_family), E_{>0}-manifolds (existsUnique_causality_ealpha), the OQ-82 reflection at κ > 0; audit minor; the audit's probe shows hiso_family feeds hiso_massAModel_of_sing, so existence at every E≥0-manifold is now a ten-line assembly (T-ett-e-models-bprime)
- T-ett-measures-ealpha: one finite measure admissible both ways at every E_κ (λ₃ as printed, MeasuresEAlpha.modelMeasures, paper_measures_local), and the static ℝ × X layer (null frontiers for dt ⊗ ν, the class result, restriction through property 3's local form); audit minor
- planner [r] corrections (roadmap, not the paper): the polar-pushed Gaussian charges the apex (it is admissible nonetheless); bprime-ealpha's rotation offset is fixed mod κ′ only by a second connectedness step; massa's « uniqueness at E_π », « E₀'s cross-type case » and « trans_chart_mem_aeAtlas » ([r] superseded or wrong tool: isAEChart_refl); T-ett-e-models-bprime's holonomy route for E₀ ↔ E_κ is superseded
- gates: lean-causal ✓, roadmap ✓, ledgers ett/barbot/sbierski-mghd/ers-predictability ✓, atlas ✓ (lean-causal facts at fd909b6, clean; edges refreshed), hub: no new red
- commits: 263df71 3888285 fd909b6 674276f (+ this)
- wall time: 17:53–18:49 (Paris); agents: 3 closers, 3 audits (/ett-programme stopped on the weekly API limit, so lean-causal was ours)
- new OQ: none (next free OQ-87); lean-causal kb 0151–0158
- for the next planner: T-ett-e-models-bprime is now an assembly only (hiso_massAModel_of_sing fed with hiso_family, then massA_singular_models), then T-ett-singular-instance; optional tidy: stale strict docstrings MassADEC25.lean l.79–83, 98–99, 484–485 and EAlphaGX.lean l.94–96 (« no family / no witness yet »), beside T-ett-docstrings-sing0; hoist candidates isAEChart_restrOpen, the duplicated eq_of_eventuallyEq_of_continuousAt, chartIso_shiftIso and ConeRot
- next: plan (rule 2: only master T-ett-docstrings-sing0 is ready)

## 2026-11-21 19:10 · plan · —
- why: rule 2 (no ready closer after wave 21)
- result: 126 -> 127 targets. Promoted:
  - T-ett-e-models-bprime: re-scoped to the assembly, hiso_massAModel_of_sing fed with hiso_family, then massA_singular_models. It now carries the three corollaries at every E≥0-manifold, with witnesses at E₀ and E_π over the whole family. Labels widened. Its holonomy [r] is marked superseded.
  - T-ett-sfa-local: its dependency on e-models-bprime is replaced by bprime-ealpha (done), since the cross-type and κ′ = κ invariances are already proved.
  - T-ett-measures-manifolds: the model's convex set is chosen first; DEC-7's StronglyCausal is used; a K-transport lemma under ChartIso and a family Borel instance are still to write.
  - T-ett-sfa-btz-e0: split; it keeps singularPastAt and Iplus_of_lt.
- added: T-ett-sfa-line-e0 (planned: the line field and the E₀-manifold assembly; Mathlib at the pin has no classification of 1-manifolds).
- T-ett-singular-instance stays planned: its scope is now folded into e-models-bprime. Close it on that target's commit if the audit confirms, and re-point the two ledger rows that name it (defi:causal_Ealpha, rem:mesure_unilaterale).
- T-ett-docstrings-sing0's scope widened to the newly stale strict docstrings (MassADEC25, EAlphaGX, BPrimeE0; MassAModelsInstance and BPrimeEAlpha if it runs after e-models-bprime).
- Hoist candidates were considered and not added.
- outside lean-causal nothing is closable without a ruling. The rulings that would unblock the most: BBS-Q1 (63 rows), OQ-63 (11), OQ-42 (7), T-yamabe-scope with OQ-44 (7), OQ-45 (a) (6). Inside ETT the marks wait on OQ-34 (22), OQ-35 (20), OQ-18 (8), OQ-82 (7), OQ-64 (6).
- gates: roadmap ✓, atlas ✓
- wall time: 18:52–19:10 (Paris); agents: 1 (planner)
- next: wave of T-ett-e-models-bprime, T-ett-sfa-local, T-ett-measures-manifolds (lean-causal; sfa-local writes under Causal/Port)

## 2026-11-21 20:05 · wave of 3 · T-ett-e-models-bprime, T-ett-sfa-local, T-ett-measures-manifolds (and T-ett-singular-instance)
- T-ett-e-models-bprime: (b′) between every two E≥0 models (hiso_massAModel) and the three corollaries cor:massA_causalite, cor:massA_cac, cor:pushup_sing at every E≥0-manifold with no model hypothesis left (massA_singular_all); the (G,X) sentence of defi:causal_Ealpha at every E≥0-manifold (causal_Ealpha_manifolds); witnesses E₀, E_π; T-ett-singular-instance, folded into it by the 19:10 plan, closes on the same commit; the rows now wait on readings only (OQ-18, OQ-82, OQ-34/35, OQ-64 as a reading); audit minor
- T-ett-sfa-local: SingularFlatAxioms' chartwise fields at every E≥0-manifold, mixed ones included (rem:btz_pas_tarentin, rem:sing_tarentin; sing_α read through the X_A-charts, type invariance = brunswic2021cauchy Cor. 1.5); singularFlatAxioms_iff leaves the four line fields; the closer's cross-type finding was overstated (the paper's every-chart reading gives it from two charts) and is curated as a citation remark (Cor. 1.5, never cited) at defi:causal_Ealpha; sing_{2π}(M) = ∅ settled (DEC-25, DEC-74; the l.2185 convention is OQ-25's); audit minor
- T-ett-measures-manifolds: ModelMeasures at every strongly causal E≥0-manifold; the chart transfer split into the ETT-layer Causal/MeasureTransfer.lean at graduation; finding (proof-level): l.1734–1743's restriction_convexe applied in the model needs φ(U_p) causally convex there (cutDiamond_separates; the audit corrected its « relatively compact » and gave a relatively compact example by hand), merged with T-ett-measures-e0's property-3 finding into one suggested wording; audit minor
- gates: lean-causal ✓, roadmap ✓, ledgers ett/barbot/sbierski-mghd/ers-predictability ✓, atlas ✓ (lean-causal facts at 3afcf7f, clean), hub: no new red
- commits: c0c402c 29883c4 3afcf7f 9a23398 (+ this)
- wall time: 19:13–20:05 (Paris); agents: 3 closers, 3 audits
- new OQ: none (next free OQ-87); lean-causal kb 0159–0166
- not done (noted): lean-causal/README.md's module table lists none of the atlas modules of waves 17–23 (it is /ett-programme's convention); a tidy pass could add them
- next: T-ett-sfa-btz-e0 is the only ready closer (with master T-ett-docstrings-sing0): plan (rule 2) or a wave of one

## 2026-11-21 20:25 · plan · —
- why: rule 2 (only T-ett-sfa-btz-e0 ready after wave 23)
- result: 127 -> 130 targets. The singular-flat tail is split into model-free and per-model targets.
- new and ready:
  - T-ett-line-development: model-free maximal arc through a closed set with a translation structure. It is γ onto the component, inextensible from « no limit at ±∞ », a closed embedding when injective. It avoids any classification of 1-manifolds.
  - master T-ett-readme-modules: 32 strict atlas modules have no README row.
- re-scoped:
  - T-ett-sfa-btz-e0: singularPastAt and Iplus_of_lt at the BTZ points of every E≥0-manifold, now in the SFALocal setting.
  - T-ett-sfa-line-e0: the α = 0 instance of the line development; planned, until T-ett-line-development is done.
  - T-ett-singular-sfa: assembly only, through SFALocal.singularFlatAxioms_iff.
  - T-ett-docstrings-sing0: its scope widened to the docstrings wave 23 made stale.
- new and planned: T-ett-sfa-massive-line (the α > 0 instance, massive_line). The E_κ side has no singularPastAt or Iplus_of_lt fields.
- outside lean-causal: nothing is ready. The rulings that would unblock the most are BBS-Q1 (63 rows), OQ-63 (11), OQ-42 (7), OQ-44 with T-yamabe-scope (7) and OQ-45 (a) (6). Inside ETT the marks wait on OQ-34 (24), OQ-35 (22), OQ-18 (10), OQ-82 (9) and OQ-64 (6).
- gates: roadmap ✓, atlas ✓
- wall time: 20:08–20:25 (Paris); agents: 1 (planner)
- next: a wave of T-ett-line-development and T-ett-sfa-btz-e0 (lean-causal), plus master T-ett-readme-modules

## 2026-11-21 21:15 · wave of 3 · T-ett-line-development, T-ett-sfa-btz-e0, T-ett-readme-modules
- T-ett-line-development: the model-free translation-line development (ETT layer, Causal/LineDevelopment.lean). From a translation atlas of a closed S in a Hausdorff M, every p lies on a line γ onto its component, inextensible from « no limit at ±∞ », a closed embedding when injective; exists_line and exists_chronal_line give the field shapes exactly. No classification of 1-manifolds is used. Witnesses: the timelike line, and the circle with the non-causal allRelated. Findings (proof-level): l.1529–1530 « parametrisable by ℝ » misses a compact component (non-causal M; DEC-6 keeps the lemma); l.1530's classification of 1-manifolds is uncited. Audit minor
- T-ett-sfa-btz-e0: singularPastAt and DEC-64's Iplus_of_lt at every BTZ point of every E≥0-manifold; BTZAxioms from line alone; SingularFlatAxioms ⇔ line ∧ massive_line. Beyond the target, prop:K_calcul and prop:K_monotone hold at every (causal) E≥0-manifold, so their « SingularFlatAxioms » blocker is gone (OQ-16 and the readings remain). Finding (proof-level): l.1344–1356's facts pass to M only through corollaries stated after the definition. Audit minor
- T-ett-readme-modules (master): 32 rows added to lean-causal/README.md's module table, read off the docstrings (3699857). Tell /ett-programme when it resumes (2026-11-27)
- roadmap: T-ett-sfa-line-e0 and T-ett-sfa-massive-line moved to ready by their blocks' own condition (T-ett-line-development done)
- gates: lean-causal ✓, roadmap ✓, ledgers ett/barbot/sbierski-mghd/ers-predictability ✓, atlas ✓ (lean-causal facts at 299cce7, clean), hub: no new red
- commits: 3699857 00fdfd2 299cce7 492ad46 (+ this)
- wall time: 20:28–21:15 (Paris); agents: 2 closers, 2 audits
- new OQ: none (next free OQ-87); lean-causal kb 0167–0174
- next: wave of T-ett-sfa-line-e0 and T-ett-sfa-massive-line (then T-ett-singular-sfa)

## 2026-11-21 21:50 · wave of 2 · T-ett-sfa-line-e0, T-ett-sfa-massive-line
- T-ett-sfa-line-e0: BTZAxioms.line at every Hausdorff E≥0-manifold (SFALine.line: the charts into E₀ make sing₀(M) a translation line, one exists_eqOn_rotE0_tauShift per transition, then LineDevelopment.exists_line; no absolute minimality, no second countability); BTZAxioms there (btzAxioms); SingularFlatAxioms at every T2, second countable E₀-manifold with no field left (singularFlatAxioms_e0); at causal M, J⁻(p) is the half-line (Jminus_eq_image). Findings: the l.1530 finding refined (prop:isom supplies the translations); l.294 (introduction) states the half-line at every E≥0-manifold, true only when M is causal (sentence-level). Audit minor
- T-ett-sfa-massive-line: massive_line at every Hausdorff E≥0-manifold (SFAMassiveLine.massive_line, one prop_isom_local per transition, exists_chronal_line); l.1341 read in M (sing_locallyChronal, component_timelike); SingularFlatAxioms at every E_{>0}-manifold outright; E_π the library's first SingularFlatAxioms witness with a non-empty massive line. Findings appended to existing entries (l.1530 for every α, with the implicit orientation; l.1341). Audit minor
- the four line fields are all proved: SingularFlatAxioms at every Hausdorff, second countable E≥0-manifold with an absolutely minimal causality is one application of SFABTZ.singularFlatAxioms_iff_lines (an audit probe checked it), which is T-ett-singular-sfa (all its dependencies done; for the planner to promote), then T-ett-singular-rows
- roadmap slip, repaired before dispatch: moving the two targets to ready with --evidence (previous iteration) had replaced the planner's scope; restored from adf50ad (memory noted)
- gates: lean-causal ✓, roadmap ✓, ledgers ett/barbot/sbierski-mghd/ers-predictability ✓, atlas ✓ (lean-causal facts at a303a95, clean), hub: no new red
- commits: 7072b90 a303a95 b03a55e (+ this)
- wall time: 20:4x–21:50 (Paris); agents: 2 closers, 2 audits
- new OQ: none (next free OQ-87); lean-causal kb 0175–0179
- next: plan (rule 2): promote T-ett-singular-sfa (and with it the MeasuresManifolds e0 conditionals made unconditional, sfa-line-e0 AUDIT-1 suggestion_review), then T-ett-singular-rows; master T-ett-docstrings-sing0 is ready (exclusive)

## 2026-11-21 22:10 · plan · —
- why: rule 2 (no ready closer after wave 26)
- result: 130 -> 133 targets; every edited evidence keeps its old text as a prefix.
- Promoted T-ett-singular-sfa, re-scoped to:
  - the one-line assembly;
  - SingularFlatSpacetime and the natural-causality form;
  - the MeasuresManifolds conditionals made unconditional;
  - for after its audit, where each of the 14 rows naming it must be re-pointed.
- Re-scoped T-ett-singular-rows (planned) to the Section 3.3 K rows: lem:past_BTZ (b), cor:K_injectif, prop:K_densite_sing, cor:K_ordre, lem:cup_cap_BTZ in DEC-19's form, rem:K_plongement_hypotheses, cor:K_ordre_Sigma.
- Added T-ett-singular-rows-local (ready): lem:J_int, lem:cup_cap_sing, and the E≥0 sentences of rem:tarentin_exemples, rem:lorentz_tarentin and rem:pas_plat (ii). Their hypotheses are all available now.
- Added T-ett-cupcap-btz-cex (ready): DEC-19's by-hand counterexample to CupCapBTZAsPrinted at E₀ ∖ {w}; one step is [r].
- Added T-ett-singular-rows-geroch (planned): rem:mesure_unilaterale, rem:mesure_unilaterale_ptr, theo:geroch_sing (i)⇒(ii)/(iii).
- Widened T-ett-docstrings-sing0. Nothing promotable in the CBG pair.
- outside lean-causal: nothing is closable without a ruling. The rulings that would unblock the most are BBS-Q1 (63 rows), OQ-63 (11), OQ-42 and OQ-44 (7 each), and OQ-45, OQ-43 and OQ-68 (6 each). Inside ETT the marks wait on OQ-34 (26), OQ-35 (24), OQ-18 (15), OQ-82 (14) and OQ-64 (6).
- gates: roadmap ✓, atlas ✓
- wall time: 21:0x–22:10 (Paris); agents: 1 (planner)
- next: a wave of T-ett-singular-sfa, T-ett-singular-rows-local and T-ett-cupcap-btz-cex. After T-ett-singular-sfa graduates, its 14 rows must be re-pointed, or stale_blockers fails.

## 2026-11-21 22:52 · wave of 3 · T-ett-singular-sfa, T-ett-singular-rows-local, T-ett-cupcap-btz-cex
- T-ett-singular-sfa: SingularFlatAxioms at every Hausdorff, second countable E≥0-manifold, as the one-line assembly. SingularFlatSpacetime iff M is connected; existence and uniqueness of the natural causality. prop:mesure_admissible and rem:singular_flat_spacetime_therefore now hold with no hypothesis left. The 14 rows that named it in blocked_on are re-pointed. Audit minor.
- T-ett-singular-rows-local: lem:J_int, lem:cup_cap_sing, the E≥0 sentences of rem:tarentin_exemples and rem:lorentz_tarentin, and rem:pas_plat (ii), at every E≥0-manifold.
  - Finding: every E≥0-manifold is causally plain, so « it fails in the two families » (l.290, and the abstract and introduction) is refuted for the singular family. This is evidence for OQ-16.
  - Audit: AUDIT-1 major, for four unintended docstring marks. One closer fix round removed them, with statements and proofs unchanged; AUDIT-2 minor.
- T-ett-cupcap-btz-cex: CupCapBTZAsPrinted is refuted in Lean at E₀ ∖ {w}. DEC-19's by-hand finding is now formalized with no proviso left. The proof breaks where it needs J⁺(z) closed. Audit minor.
- roadmap:
  - T-ett-singular-rows and T-ett-singular-rows-geroch are moved to ready, by their blocks' own condition.
  - T-ett-docstrings-sing0's evidence gains the three stale « by hand » docstrings.
  - Evidence was appended, never replaced.
- gates: lean-causal ✓, roadmap ✓, ledgers ett/barbot/sbierski-mghd/ers-predictability ✓, atlas ✓ (lean-causal facts at 321436f, clean), hub: no new red
- commits: 1d2e5a5 f823443 321436f b5ef07b (+ this)
- wall time: 22:13–22:52 (Paris); agents: 3 closers, 4 audits (one re-audit), 1 fix round
- new OQ: none (next free OQ-87); lean-causal kb 0180–0186
- next: a wave of T-ett-singular-rows and T-ett-singular-rows-geroch; T-ett-docstrings-sing0 runs between waves

## 2026-11-21 23:38 · wave of 2 · T-ett-singular-rows, T-ett-singular-rows-geroch
- T-ett-singular-rows: the seven Section 3.3 K rows hold at every Hausdorff, second countable E≥0-manifold, through SFAManifolds.singularFlatAxioms. They are lem:past_BTZ (b), cor:K_injectif, prop:K_densite_sing, cor:K_ordre, lem:cup_cap_BTZ in DEC-19's form, rem:K_plongement_hypotheses and cor:K_ordre_Sigma. Weaker-hypothesis forms are kept beside them. This is the first non-vacuous cup_cap_BTZ certificate at a BTZ point. Audit minor.
- T-ett-singular-rows-geroch:
  - rem:mesure_unilaterale and rem:mesure_unilaterale_ptr hold at every E≥0-manifold.
  - theo:geroch_sing: (i)⇒(ii), (i)⇒(iii) and (ii)⇒(iii) hold at M. (iii)⇒(i) and the equivalence stay in the scaffold, in CausalScaffold.SingularRowsGerochEquiv, on one tagged sorry (OQ-32, T-ett-geroch-iii-i).
  - Finding: an admissible measure forces causality.
  - Audit minor.
- roadmap:
  - Appended to T-ett-geroch-iii-i's evidence: where the step at genuine E≥0-manifolds lives, and why OQ-33's witness does not reach it.
  - Appended to T-ett-docstrings-sing0's evidence: four more stale docstrings.
  - Evidence was appended, never replaced.
- gates: lean-causal ✓ (strict 0 sorry in 285 files; scaffold 6 in 7), roadmap ✓, ledgers ett/barbot/sbierski-mghd/ers-predictability ✓, atlas ✓ (lean-causal facts at 73ee7ca, clean), hub: no new red
- commits: 6c46fb8 73ee7ca 0422ede (+ this)
- wall time: 22:55–23:38 (Paris); agents: 2 closers, 2 audits
- new OQ: none (next free OQ-87); lean-causal kb 0187–0191
- next: plan (rule 2). The only ready non-planner target is T-ett-docstrings-sing0 (master, exclusive in lean-causal), which runs between waves. The singular-flat track is complete; the remaining ETT marks wait on OQ-18, OQ-34/35, OQ-64, OQ-82, OQ-16 and OQ-32/33.

## 2026-11-22 00:10 · plan (rule 2: no ready closer target after wave 29)
- result: 133 -> 136 targets.
  - Added T-ett-sigma-separe (ready, p6): lem:Sigma_separe without ψ at every globally hyperbolic, T2, second countable E≥0-manifold; this discharges cor:K_ordre_Sigma's hS and gives both directions of lem:Cauchy_plongement_toutes.
  - Added T-ett-bubble-kplus (ready, p7): rem:K_neq_I's bubble sentence, recorded « open » at Causal/LinesReachable.lean:31, is refuted under prop:tarentin_fort_K's hypotheses by Minkowski space with one spoke. It is to be stated as an AsPrinted-style Prop and refuted, with no mark.
  - Added T-ett-geroch-split-flow (planned, p7, depends on T-ett-sigma-separe): theo:geroch_sing's « Moreover » from any causal flow, with E₀'s τ-translation as a witness.
- rejected: every other open row waits on a ruling, on /ett-programme (CBG pair, Lorentzian rows, lem:C_ext_connexe) or on mathematics DEC-136 leaves open (T-gx-troyanov for s ≥ 5). lem:image_diamant and lem:passe_pgcd need the limit-curve step of CausalScaffold.GerochCauchy.
- research: none. Step 1 gave two ready closers, so T-3p1-funnel-lemma and T-bbs-archive are still ready.
- for the author: programme/roadmap.toml has ready closer targets while /ett-programme is paused until 2026-11-27, e.g. T-abs-ers-4-72-second-countable, T-abs-c-ext-connexe-*, T-abs-galileo-ladder and T-loc-ealpha-tidy. /atlas-team does not run them unless you say so.
- gates: roadmap ✓, atlas ✓
- wall time: 23:41–00:10 (Paris); agents: 1 (planner)
- next: a wave of T-ett-sigma-separe and T-ett-bubble-kplus (both lean-causal). T-ett-docstrings-sing0 (exclusive) runs between waves.

## 2026-11-22 00:47 · wave of 2 · T-ett-sigma-separe, T-ett-bubble-kplus
- T-ett-sigma-separe: lem:Sigma_separe's « In particular » holds with no ψ for every Cauchy surface. Over SingularFlatAxioms it needs causality only (sigma_separe_of_isCausal; global hyperbolicity is not used) and it holds at every causal, T2, second countable E≥0-manifold. Two rows now carry no Lean hypothesis at globally hyperbolic E≥0-manifolds:
  - cor:K_ordre_Sigma, for every Cauchy surface (hS discharged);
  - lem:Cauchy_plongement_toutes, in both directions.
  The E₀ witness exercises the BTZ case. Unmarked (OQ-18, OQ-34, OQ-35, OQ-82). Audit minor: the l.2067–2068 finding is worded as a gain in route, not in class.
- T-ett-bubble-kplus: rem:K_neq_I's bubble sentence (l.872–875) is refuted as printed under prop:tarentin_fort_K's hypotheses without causal plainness. The witness is Minkowski space with one spoke; the K⁺ form follows by time reversal. True form from lem:K_facile: a bubble meets K iff it persists. Findings on l.872–875, with a suggested wording, and on l.140–141. Unmarked. Audit minor: the general ℝ × E witness is second countable only for E separable, and the docstring was fixed at graduation.
- roadmap:
  - T-ett-geroch-split-flow is promoted to ready, by its block's condition (no global hyperbolicity needed).
  - T-ett-docstrings-sing0's evidence gains LinesReachable.lean:31.
  - Evidence was appended, never replaced.
- README: 12 module-table rows, for the three new modules and the nine atlas modules of waves 24–29.
- gates: lean-causal ✓ (strict 0 sorry in 288 files; scaffold 6 in 7), roadmap ✓, registers ✓, ledgers ett/barbot/sbierski-mghd/ers-predictability ✓, atlas ✓ (lean-causal facts at c7fa3bc, clean), hub: no new red
- commits: 13e7bf0 713637d c7fa3bc c841f8b (+ this)
- wall time: 00:11–00:47 (Paris); agents: 2 closers, 2 audits
- new OQ: OQ-87 (the bubble sentence: general implication or a claim about the cited C⁰ examples; l.140–141 pointwise or global). It bears on the wording of findings only. lean-causal kb 0192–0198.
- next: T-ett-geroch-split-flow is the only ready closer. That is fewer than two, so rule 2 calls for a plan; the last planner run was one iteration ago. T-ett-docstrings-sing0 (master) can run between waves.

## 2026-11-22 00:59 · plan (rule 2: one ready closer target after wave 30)
- result: 136 -> 137 targets.
  - Added T-ett-diamant-rows (ready, p6): lem:image_diamant and lem:passe_pgcd at every pair of Hausdorff, second countable E≥0-manifolds, with no Lean hypothesis left. Last run rejected these rows, but the compactness no longer needs the limit-curve step. The library's Zorn route (Causal/Flat/CBGCompact.lean) asks for J⁻ of an open set to be open, which takes a few lines from push-up and Z⁺, and for J^±(S) closed, which wave 30 proved. The time-reversed compactness does not follow by duality (Z⁻ fails at BTZ points), and image_diamant does not need it.
  - Noted on T-ett-cbg-e0 (planned): A2's future-form compactness field is the one T-ett-diamant-rows proves.
  - T-3p1-theorem-g (planned) now also depends on T-bbs-rp1-circles. Its statement needs HS-spheres and « hyperbolic of degree 0 », which wait on BBS-Q1.
- rejected: (iii)⇒(i) (OQ-32/33: the compactness route needs a closed ≤ and a time function); the CBG rows (T-ett-cbg-e0 chain, /ett-programme); lem:C_ext_connexe (/ett-programme); the DEC-17 definitions; rem:non_separe_cas (OQ-14).
- research: none (two ready closers); T-3p1-funnel-lemma and T-bbs-archive stay ready.
- gates: roadmap ✓, atlas ✓
- wall time: 00:48–00:59 (Paris); agents: 1 (planner)
- next: a wave of T-ett-diamant-rows and T-ett-geroch-split-flow (both lean-causal, disjoint new files, strict-bound).

## 2026-11-22 01:31 · wave of 2 · T-ett-diamant-rows, T-ett-geroch-split-flow
- T-ett-diamant-rows: lem:image_diamant and lem:passe_pgcd hold at every pair of Hausdorff, second countable E≥0-manifolds, with no Lean hypothesis left. passe_pgcd comes as printed and for every p ∈ closure(range i).
  - The compactness of J⁺(Σ) ∩ J⁻(p) goes by CBGCompact's Zorn, with no limit curves. Its inputs are J⁻ of open sets open (the new model-free isOpen_Jminus_of_pushUp) and J^±(Σ) closed.
  - The time-reversed compactness is not proved: Z⁻ fails at BTZ points.
  - The witnesses are at the identity, where the inclusions are trivial; this is disclosed on both rows. The library has no Cauchy extension that is not onto.
  - Unmarked. Audit minor.
- T-ett-geroch-split-flow: theo:geroch_sing's « Moreover » holds from any causal flow, with no global hyperbolicity, connectedness or openness hypothesis. VecteurFlow ⇔ IsCausalFlow, with the openness proved.
  - lem:Sigma_separe's equalities hold for that ψ, with a model-free form that needs no closedness.
  - E₀'s τ-flow is causal and null. VecteurFlow is inhabited at E₀, and geroch_sing_split and K_ordre_Sigma_of_splitting are instantiated.
  - No chronal causal flow exists once there is a BTZ point.
  - lem:vecteur at a general M stays a named flow: there is no differentiable structure.
  - Unmarked. Audit minor, with four docstring and finding wordings fixed at graduation. The REPORT's three reading questions are moot, per the audit: no OQ.
- roadmap: T-ett-docstrings-sing0's evidence gains SingularRowsGeroch.lean:115, SingularRowsK.lean:141 and Splitting.lean:76 (appended).
- gates: lean-causal ✓ (strict 0 sorry in 291 files; scaffold 6 in 7), roadmap ✓, ledgers ett/barbot/sbierski-mghd/ers-predictability ✓, atlas ✓ (lean-causal facts at 543ea3a, clean), hub: no new red
- commits: 340902c 543ea3a 3a4401f (+ this)
- wall time: 01:00–01:31 (Paris); agents: 2 closers, 2 audits
- new OQ: none (next free OQ-88); lean-causal kb 0199–0206
- next: plan (rule 2: no ready closer). T-ett-docstrings-sing0 (master, exclusive, p10) has been starved: rule 2 always precedes it, and a closer in lean-causal always excludes it. Raise this with the planner.

## 2026-11-22 01:50 · plan (rule 2: no ready closer target after wave 31)
- result: 137 -> 139 targets.
  - Added T-ett-cauchy-ext-e0 (ready, p6): a Cauchy extension between E≥0-manifolds that is not onto, the open past set {T < 1} of E₀ with its inclusion. With it, image_diamant, passe_pgcd_printed (both branches, at frontier points) and cauchy_plongement_toutes_manifolds get witnesses that are not at the identity, answering T-ett-diamant-rows AUDIT-1.
  - Added T-ett-diamant-past (ready, p7): J⁻(Σ) ∩ J⁺(p) is compact, by a route other than duality: J⁺ of open sets is open, in four cases, at causal SFA spacetimes. This is A2's second compactness field (theo:CBG).
  - T-ett-docstrings-sing0 goes from p10 to p5, so that `wave` picks it alone next. Rule 2 and its exclusivity had starved it, and making it non-exclusive would race closers' builds on shared oleans.
  - Note on T-ett-cbg-e0: after T-ett-diamant-past, all A2 fields but typeAgreement's chain hold at E≥0-manifolds.
- rejected: (iii)⇒(i) (OQ-32: a closed ≤ and a time function); the CBG pair (/ett-programme); lem:C_ext_connexe and prop:Cauchy_pgcd; lem:vecteur (no differentiable structure); the time-reversed forms of image_diamant and passe_pgcd (not in the paper); DEC-8 openness at E≥0-manifolds (no row).
- research: none (two ready closers). The planner notes that T-3p1-funnel-lemma and T-bbs-archive are starved the same way the docstrings target was.
- gates: roadmap ✓, atlas ✓
- wall time: 01:33–01:50 (Paris); agents: 1 (planner)
- next: T-ett-docstrings-sing0 (master, alone in lean-causal), then a wave of T-ett-cauchy-ext-e0 and T-ett-diamant-past.

## 2026-11-22 02:07 · wave of 1 · T-ett-docstrings-sing0 (master)
- T-ett-docstrings-sing0: 25 strict docstrings in lean-causal corrected. Prose only: no statement, proof or mark changes.
  - Each sentence that said the library lacks an object, or that a done target is still to come, now names what exists: E₀ and E_α with the DEC-25 reading; E0.singularFlatAxioms and its BTZ-branch instances; the two by-hand findings, now formalized; nonvacuous_e0_chain; the model packaging and (b′); the SFA field and assembly theorems; the wave 30–31 witnesses.
  - Where a claim still holds, it is kept, narrowed.
  - ETTSection4 is re-pointed at T-ett-cbg-e0.
  - Not touched: /ett-programme's files, and SingularRowsDiamond's SCOPE, which is for the next wave.
- gates: lean-causal ✓ (full rebuild; strict 0 sorry in 291 files; scaffold 6 in 7), roadmap ✓, ledgers ett/barbot/sbierski-mghd/ers-predictability ✓ (stamp only), atlas ✓ (lean-causal facts at 8786718), hub: no new red
- commits: 8786718 662ab55 (+ this)
- wall time: 01:55–02:07 (Paris); agents: none (master)
- next: a wave of T-ett-cauchy-ext-e0 and T-ett-diamant-past. At their graduation, SingularRowsDiamond.lean's SCOPE (:79–86) is re-worded.

## 2026-11-22 02:56 · wave of 2 · T-ett-cauchy-ext-e0, T-ett-diamant-past
- T-ett-diamant-past: A2's time-reversed compactness, J⁻(Σ) ∩ J⁺(p) compact, holds at every globally hyperbolic, Hausdorff, second countable E≥0-manifold with no hypothesis left, verbatim the field's conclusion.
  - The route is not duality: J⁺ of open sets is open at every E≥0-manifold, BTZ points included, with no causality, T2 or second countability.
  - Both A2 compactness fields now hold at E≥0-manifolds.
  - Unmarked. Audit minor (M-level decls only; one docstring narrowed).
- T-ett-cauchy-ext-e0: the first Cauchy extension between E≥0-manifolds that is not onto, {T < a} ⊂ E₀.
  - lem:image_diamant, lem:passe_pgcd (as printed, both branches at frontier points) and lem:Cauchy_plongement_toutes are now witnessed off the identity. It is a past set, so the conclusions there are immediate; this is disclosed.
  - The past-set lemma is ported verbatim from lean-gx. The planner's step (b) failed as cited, since CurvesExtend is image containment only (kb/0212).
  - Unmarked. Audit minor (docstring reworded).
- master: SingularRowsDiamond's SCOPE now names both new modules; kb/0201 updated.
- gates: lean-causal ✓ (strict 0 sorry in 293 files; scaffold 6 in 7), roadmap ✓, ledgers ett/barbot/sbierski-mghd/ers-predictability ✓, atlas ✓ (lean-causal facts at a2924ea, clean), hub: no new red
- commits: 99e9e06 a2924ea 35e1933 (+ this)
- wall time: 02:08–02:56 (Paris); agents: 2 closers, 2 audits
- new OQ: none (next free OQ-88); lean-causal kb 0207–0214
- next: plan (rule 2: no ready closer). The planner research targets T-3p1-funnel-lemma and T-bbs-archive are still waiting.

## 2026-11-22 03:36 · plan + research (rule 2: no ready closer target after wave 34)
- result: 139 -> 140 targets.
  - Added T-ett-sc-cauchy-e0 (ready, p7, lean-causal): A2's last field, secondCountable_of_cauchy, at E≥0-manifolds. A connected, Hausdorff E≥0-manifold with a second countable Cauchy surface is second countable, with no global hyperbolicity used. The route is [r]: Reg M second countable (DEC-49), countably many singular lines each meeting Σ, Lindelöf, then a countable chart cover.
  - Note on T-ett-cbg-e0: after T-ett-sc-cauchy-e0, every A2 field holds at E≥0-manifolds. A1, A3, A4 and LocalModel still need gx.
- rejected:
  - T-ett-cbg-e0 waits on the T-ett-cbg-typeagreement chain (/ett-programme).
  - DEC-8 CausallyOpen has no row (a ladder fact).
  - lem:C_ext_connexe's E≥0 form duplicates /ett-programme's ready T-abs-c-ext-connexe-second-countable, which certifies more.
  - prop:Cauchy_pgcd needs a morphism reading (DEC-17 vs DEC-60).
  - (iii)⇒(i) stays on OQ-32.
- research:
  - T-3p1-funnel-lemma done (3443270): Lemma F holds at the [r] level by the lifted holonomy (NOTES-3+1 N9). N5's minimiser sketch fails once a cone angle is ≥ π; it holds when every angle is < π. N9 §7 reads N5's Theorem G parabolic row differently.
  - T-bbs-archive partial (06760c5): CFGO 1994 and Matschull 1999 archived. Gott, CFG 1992, DJtH and 't Hooft need journal copies. It stays ready.
- new OQ: OQ-88 (Θ₋ as the angle of the lifted holonomy; bears on OQ-36); OQ-89 (Theorem G's parabolic row).
- gates: roadmap ✓, registers ✓, atlas ✓, hub: no new red
- wall time: 02:57–03:36 (Paris); agents: 1 (planner)
- next: T-ett-sc-cauchy-e0 is the only ready closer, which is fewer than two, so rule 2 calls for a plan again. The roadmap is nearly exhausted without rulings.

## 2026-11-22 04:13 · short plan (none) + wave of 1 · T-ett-sc-cauchy-e0
- short plan (rule 2): no second closer target. Every non-ETT row waits on a ruling or a needs-ruling target; the kb/0061 hoists have at most two consumers. No commit. The single ready closer was then dispatched alone, since re-planning could not make progress.
- T-ett-sc-cauchy-e0: A2's last field, secondCountable_of_cauchy, holds in its own form at every Hausdorff, connected E≥0-manifold.
  - The core theorem needs no global hyperbolicity and no absolute minimality.
  - Every A2 field now holds at E≥0-manifolds. The E₀ CBG instance still waits on T-ett-cbg-e0, via /ett-programme.
  - The witnesses are vacuous in spirit, which is disclosed.
  - Finding on rem:CBG_manquant (i).
  - Unmarked. Audit minor.
- gates: lean-causal ✓ (strict 0 sorry in 294 files; scaffold 6 in 7), roadmap ✓, ledgers ett/barbot/sbierski-mghd/ers-predictability ✓, atlas ✓ (lean-causal facts at cf4fa76, clean), hub: no new red
- commits: cf4fa76 291beee (+ this)
- wall time: 03:38–04:13 (Paris); agents: 1 planner, 1 closer, 1 audit
- new OQ: none (next free OQ-90); lean-causal kb 0215–0217
- next: the wave is empty. Rule 5 applies: T-bbs-archive (planner, partial; the six remaining references need journal copies, not on arXiv). If that run cannot archive anything, rule 6 applies: idle, waiting on rulings.

## 2026-11-22 04:29 · research (rule 5: T-bbs-archive), then idle: waiting on rulings
- T-bbs-archive: four more references are archived from legitimate free sources (0e2c51a): DJtH 1984 and 't Hooft 1993 from 't Hooft's Utrecht page, DJtH 1992 from CaltechAUTHORS, 't Hooft 1992 from the Utrecht repository. 't Hooft 1992 is a scan with no text layer and has no quotes yet. NOTES-3+1 N10 records three things:
  - N4's attribution to CFG/DJtH 1992 is wrong as worded; the result is CFGO's.
  - N5's 8πG normalisation checks out against DJtH 1984.
  - 't Hooft's crunch concerns closed universes.
  
  Still missing: Gott 1991 and CFG 1992 (APS paywall), and N5-4's phase-space reference, which is never named. The target is blocked on OQ-90 (new).
- idle: the wave is empty and no planner target is ready. Every open target waits on a ruling:
  - needs-ruling: T-bz-transcription-check, T-yamabe-scope, T-egf-families (/egf-programme), T-gfn-doubledag-refresh, T-bbs-q1 / T-bbs-layer-home (BBS-Q1), T-syr-cited, T-bz-chapter3, T-yamabe-lower-bound, T-syr-empty-corollary, T-barbot-terminal.
  - blocked on an OPEN OQ: T-ett-geroch-iii-i (OQ-32), T-bz-c2-proprietes (OQ-38), T-bbs-archive (OQ-90), T-egf-universality (OQ-50), T-gx-troyanov-suspension (OQ-37), T-3p1-theorem-m-theta (OQ-36).
  - planned, waiting on /ett-programme (stopped until 2026-11-27): T-ett-cbg-typeagreement → T-ett-cbg-e0 (via T-loc-cbg-curves-default). T-gx-troyanov (s ≥ 5, mathematics under DEC-136). T-3p1-theorem-g and T-bbs-hs-model / T-bbs-rp1-circles (BBS-Q1).
  - ETT marks wait on OQ-16, OQ-18, OQ-34, OQ-35, OQ-64, OQ-82 and OQ-87.
- gates: roadmap ✓, registers ✓, atlas ✓, hub: no new red
- wall time: 04:15–04:29 (Paris); agents: 1 (planner)
- the loop stops here (rule 6). The rulings that would unblock the most are BBS-Q1 (63 rows), OQ-63, OQ-42, OQ-44, OQ-34/35, OQ-18 and OQ-82. Also: whether /atlas-team may run /ett-programme's ready targets while it is paused.

## 2026-11-22 06:23 · idle: waiting on rulings
- No DEC row since DEC-141, and every OQ that blocks a target is still OPEN: OQ-16, OQ-18, OQ-32, OQ-34, OQ-35, OQ-36, OQ-37, OQ-38, OQ-50, OQ-82, OQ-87, OQ-88, OQ-89, OQ-90.
- The wave is empty and no planner target is ready. The waiting targets are the ones the 04:29 entry lists: the needs-ruling questions (BBS-Q1, T-yamabe-scope, T-syr-cited, T-bz-chapter3, T-bz-transcription-check, T-barbot-terminal, T-gfn-doubledag-refresh, T-yamabe-lower-bound, T-syr-empty-corollary, T-egf-families), the targets blocked on OPEN OQs, and the CBG pair behind /ett-programme (stopped until 2026-11-27).
- The loop stops (rule 6).

## 2026-11-22 19:03 · idle: waiting on rulings
- New since 06:23: DEC-142 to DEC-146, all EGF's (OQ-83, OQ-84, OQ-85, OQ-47, OQ-48; /egf-programme's, DEC-141). None rules a needs-ruling question or an OQ that an /atlas-team target waits on. OQ-16, OQ-18, OQ-32, OQ-34, OQ-35, OQ-36, OQ-37, OQ-38, OQ-82, OQ-87, OQ-88, OQ-89 and OQ-90 are still OPEN.
- The wave is empty and no planner target is ready; the waiting targets are as listed at 04:29. The loop stops (rule 6).

## 2026-11-22 19:40 · wave of 6 · T-gfn-absorb, T-bz-apply-rulings, T-syr-2026-import, T-gx-troyanov-theorem-c, T-yamabe-analysis (+ T-hub-public-mirror)
- T-gfn-absorb (master): closed. GFNBoundsLean is subtree-merged into lean/ at 2e9865c, with its 160 commits. The submodule is gone, nothing rebuilt, and lib-check is green as a hub package. Its edit of lean-causal/README.md moved the lean-causal ledgers' stamp; those ledgers are left to /ett-programme, which committed into lean-causal at df620bf.
- T-bz-apply-rulings (master): closed. DEC-177–181 and DEC-206 are applied: ten Ch. 2 rows marked (benzecri: 64 closed, 0 partial), with docstring marks only. Prop. 6 is marked in its corrected form (DEC-178). Follow-up: a corrected-definition predicate for Déf. 1/1′ (z non-constant) with its own witness.
- T-syr-2026-import (master): partial, now blocked on OQ-91. hyperlolipop's ~/Syracuse working tree is snapshotted into papers/syracuse/programme-2026 (358 files). How SyracuseLean (v4.34.1, library `Syracuse`) relates to lean-syracuse is OQ-91.
- T-gx-troyanov-theorem-c: closed 1/1 label work. The row stays partial: GX.TroyanovTheoremC (strict, sorry-free), the narrower citation proved as a finding, the obligation rewired. Audit minor (round 1). OQ-92 is new.
- T-yamabe-analysis: partial, back to ready. The externals and the model layer are proved; the six manifold theorems are tagged sorrys. Audit minor (round 1). OQ-93 is new. A planner should split it.
- T-hub-public-mirror (master, added in session): closed. The author created LBrunswic/MathAtlas and answered the scope questions (DEC-207). `make mirror` pushes the filtered history (third-party material stripped, secret scan clean) and the atlas to https://lbrunswic.github.io/MathAtlas/, which loads with 0 page errors.
- Not dispatched: T-ett-gluing-causality (exclusive; the lean-causal lease is held by /ett-programme) and T-ett-apply-rulings (its marks edit strict lean-causal while /ett-programme elaborates there). Both are ready for when lean-causal is idle.
- gates: lean-benzecri ✓, lean-gx ✓, lean-yamabe ✓, lib-check ✓, roadmap ✓, registers ✓, atlas ✓. Hub: papers-check red only for egf (/egf-programme's) and the lean-causal ledgers awaiting /ett-programme's rebuild.
- commits: 24f4c85 773e369 ffcf0e1 636edca 0d786eb 09377ee ab72c4d 3739b4b [+ roadmap/atlas/journal]
- wall time: 18:11–19:40 UTC; agents in parallel: 2 closers, 2 auditors
- next: wave would pick T-ett-gluing-causality (only once lean-causal is free), T-ett-apply-rulings, T-yamabe-analysis (better split by the planner first), T-yamabe-companion, T-nonacyclic-source, T-atlas-overlay-refresh. A planning run is due (rule 2: the Yamabe split, the Déf. 1/1′ follow-up, T-gfn-doubledag-refresh now unblocked).

## 2026-11-22 21:00 · wave of 4 · T-yamabe-analysis (round 2), T-atlas-overlay-refresh, T-yamabe-companion, T-syr-apply-rulings
- T-yamabe-analysis (round 2): partial, back to ready. The manifold Sobolev, trace and finite-energy theorems are proved with their round-1 statements (HalfSpace, Localisation, ManifoldTheorems). Round 1's Mfd.const_of_tendsto is false as stated (no measurability of the limit), and its corrected form is proved. Audit minor. Round 3: rewire, repair ConstLimit, Rellich, trace_compact.
- T-atlas-overlay-refresh (builder, standing): lean-gx and lean-benzecri refreshed; lean-causal, lean-egf and lean-yamabe busy. papers/perforated is on the atlas. The panel shows every principal. Two -B rebuilds byte-identical, 0 page errors.
- T-yamabe-companion (master): closed. BrunswicPerforated is perforated.tex in Void Dynamics (6c57c10), ledgered as papers/perforated (31 statements, Lean root lean-yamabe). Closing yamabe's thm:lower-bound from it awaits the planner.
- T-syr-apply-rulings (master): closed. DEC-183 marks 17 rows in corrected form (Syracuse: 19 closed, 6 partial). cor:corollary is terminal (DEC-194). lem:syracuse_cycle waits on OQ-101 (new; renumbered from a collision with /ett-programme's OQ-94..100). A read-only helper drafted the row map; the master checked and applied it.
- Not run: T-nonacyclic-source. Fetching the Overleaf source with the stored credentials (DEC-200) was blocked by the permission classifier; the author was asked to place the source in Dropbox or allow the access. T-ett-gluing-causality and T-ett-apply-rulings wait while lean-causal is busy. T-yamabe-apply-rulings waits while a closer works in lean-yamabe.
- gates: lean-yamabe ✓, lean-syracuse ✓, roadmap ✓, registers ✓, atlas ✓, papers-check ✓, hub: no new red
- commits: 3af8e6b d80d6ea f49d088 59f3831 07b4c60 1034b2b 7611b07 [+ roadmap/atlas/journal]
- wall time: 19:40–21:00 UTC; agents in parallel: 1 closer, 1 builder, 1 helper, 2 auditors
- next: a planning run (rule 2 is near; the backlog wants cutting: Yamabe round 3 and thm:lower-bound from papers/perforated, the Déf. 1/1′ follow-up, papers/gfnbounds for lean/'s overlay, T-gfn-doubledag-refresh); then T-yamabe-apply-rulings, T-bz-c2-proprietes, T-gx-troyanov-suspension.

## 2026-11-22 21:40 · plan (rule 2: five iterations since the last planner run)
- roadmap-planner: 153 → 169 targets (16 added, 7 changed); `check` passes.
  - T-yamabe-analysis is cut up. The integration of round 2 is a master target (T-yamabe-integrate-r2: rewire the primes, repair ConstLimit). The Rellich criterion is a closer target (T-yamabe-rellich-criterion). The monolith narrows to Rellich's manifold half (planned), with integrate-r3 and trace-compact after it.
  - papers/perforated is cut toward yamabe's thm:lower-bound: T-perf-capacity, T-perf-star3 (ready), then T-perf-main, star-n, upper, poincare, T-yamabe-thm-lower-bound and T-perf-cor-yamabe (planned).
  - T-bz-poche-nonconstant (DEC-178 follow-up) is ready.
  - T-gfn-doubledag-refresh and T-bbs-hs-model are promoted to ready.
- The master gave T-yamabe-apply-rulings `package = "lean-yamabe"`, so the wave tool keeps it apart from the exclusive T-yamabe-integrate-r2.
- New needs-ruling (the author):
  - T-perf-dilute-limit: thm:sharp and prop:theta-examples rest on limits the paper asserts. Formalize them in full, or only what is proved?
  - T-perf-scope: five rows rest on the sharp Euclidean Sobolev constant. Formalize them now?
  - T-gfn-ledger: ledger the GFN Bounds draft as papers/gfnbounds? The public mirror would then publish it before the ICLR decision of 16 Dec.
- next: the wave picks T-yamabe-integrate-r2, T-gfn-doubledag-refresh and the overlay refresh. The lean-causal pair waits on /ett-programme, and T-nonacyclic-source waits on the author's Overleaf source.

## 2026-11-22 23:00 · wave of 6 · T-yamabe-integrate-r2, T-gfn-doubledag-refresh, T-bz-poche-nonconstant, T-bz-c2-proprietes, T-bbs-hs-model, T-gx-troyanov-suspension
- T-yamabe-integrate-r2 (master, by a Lean agent allowed to edit the scaffold): closed. The round-2 proofs carry the round-1 names, and ConstLimit asks MemLp f 2. The Yamabe scaffold is down to 2 sorrys (Rellich, trace_compact). Audit minor. Its curation missed the moved module; the hub gate caught it, fixed at 106399b.
- T-gfn-doubledag-refresh (master): closed. The 2026-09-20 run is pinned as a dated measurement and the DAG regenerated on the in-tree lean/ (733 principals). The nine proposals were re-keyed: all present, same kinds. OQ-5/6 are re-asked as OQ-102/103 (DEC-202).
- T-bz-poche-nonconstant: closed 3/3 in corrected form (DEC-178), strict. Audit minor.
- T-bz-c2-proprietes: closed 1/1 (DEC-206/177/178), strict, and the printed enonce is proved false. Audit major, on a false worked example in the REPORT (round 1), then clean (round 2). Benzécri: 65 of 66 rows closed; the last is terminal.
- T-bbs-hs-model: closed, strict. The row's mark waits on OQ-104 (« topological surface »). Audit minor.
- T-gx-troyanov-suspension: partial, blocked on OQ-105. DEC-175 (c), Aut(Σ) ≅ Aut(M), is proved; the facts reduce to Aut(Σ) = {Id} (Lefschetz–Hopf, not at the pin). Audit minor.
- Not dispatched: the lean-causal pair (/ett-programme), T-nonacyclic-source (needs the author's Overleaf source), and T-hub-paper-attribute (it touches every package's Lean while closers run).
- gates: lean-yamabe ✓, lean-benzecri ✓, lean-gx ✓, roadmap ✓, registers ✓, atlas ✓, hub: no new red (after the 106399b fix)
- commits: af013dc d03b9ba ef66194 dc8dca0 6a3fea0 3689eb0 9821949 106399b [+ roadmap/atlas/journal]
- wall time: 21:40–23:00 UTC; agents in parallel: 4 closers + 1 integration agent, 6 audits
- next: wave: T-yamabe-rellich-criterion, T-perf-capacity, T-perf-star3 (lean-yamabe, now free); T-yamabe-apply-rulings; T-hub-paper-attribute; the builder (overlay refresh for lean-gx, lean-benzecri, lean-yamabe).

## 2026-11-23 00:05 · wave of 4 · T-yamabe-apply-rulings, T-yamabe-rellich-criterion, T-perf-capacity, T-perf-star3
- T-yamabe-apply-rulings (master, done first because its marks edit strict lean-yamabe): closed. DEC-186 makes the measured-frame model of record. lem:stability and rem:sign are marked; OQ-44/74 come off the other § 6 rows, which wait on Rellich.
- T-yamabe-rellich-criterion: closed, strict. The Lp compactness criterion, sharp; its p = 2 form closes Mfd.rellich_kondrachov's goal by exact once the chart assembly lands. Audit minor.
- T-perf-capacity: def:capstar and lem:holder closed and marked, strict; lem:capstar and lem:capacitary partial on carried hypotheses (T-perf-poincare). E-L sign finding, OQ-110. Audit minor.
- T-perf-star3: blocked on OQ-109. thm:star3's proof is wrong at l.635 and in case (ii), proved against the paper. The printed constant is invalid on the model, argued (not proved) for a Riemannian dumbbell. The corrected theorem is proved, strict. Audit minor (headline qualified).
- Not dispatched: the lean-causal pair (/ett-programme), T-nonacyclic-source (the author's Overleaf source), T-hub-paper-attribute (all packages); the builder was not due.
- gates: lean-yamabe ✓, roadmap ✓, registers ✓, atlas ✓, hub: no new red
- commits: fd1141b 3eb9839 388ae54 3712347 [+ roadmap/atlas/journal]
- wall time: 23:05–00:05 UTC; agents in parallel: 3 closers, 3 audits
- next: the builder is due (overlay refresh for lean-gx, lean-benzecri, lean-yamabe); T-perf-main and T-perf-upper (after capacity), T-perf-poincare (after integrate-r2 and star3: star3 is blocked, so it waits); T-hub-paper-attribute; Rellich's manifold half (T-yamabe-analysis, planned).

## 2026-11-23 01:05 · wave of 3 · T-perf-main, T-perf-upper, T-atlas-overlay-refresh
- T-perf-upper: closed. thm:upper and rem:notF1 marked, strict. thm:upper is true but lossy: Hölder removes the (1−ρ)^{-2} and the proviso. Audit minor.
- T-perf-main: blocked on OQ-111. thm:main is proved over the model, strict: under AbsLatticeApprox, and in a signed form needing no lattice property; eq:main-asymp with an explicit O(F²) remainder, uniform in θ. Audit major on a false claim in the REPORT (« C¹ lacks thm:main for N ≥ 4 »), withdrawn in one fix round with the hypothesis weakened; re-audit minor.
- T-atlas-overlay-refresh (builder): lean-gx, lean-benzecri, lean-yamabe and lean-syracuse refreshed; papers/perforated's first edges. Two -B runs byte-identical, 0 page errors.
- OQ-111 (thm:main readings) and OQ-112 (the convention for carried existence hypotheses) are new.
- gates: lean-yamabe ✓, roadmap ✓, registers ✓, atlas ✓. Hub: papers-check red only for papers/ett (plus gate-tests, which reruns it), from /ett-programme's uncommitted lean-causal refactor (lem:Sigma_separe's declarations moved). No atlas commit touches lean-causal or papers/ett.
- commits: ba1db2f 48e5107 68b1e81 [+ roadmap/atlas/journal]
- wall time: 00:10–01:05 UTC; agents in parallel: 2 closers, 1 builder; 3 audits plus 1 re-audit
- next: what stays ready is the lean-causal pair (/ett-programme), T-nonacyclic-source (the author), T-hub-paper-attribute (all packages) and T-bz-chapter3 (a transcription for the author to check). T-perf-poincare and the companion's thm:lower-bound chain wait on OQ-109/111 and T-perf-star3. A planning run is due soon.

## 2026-11-23 02:15 · wave of 3 · T-yamabe-analysis (round 3), T-yamabe-integrate-r3, T-bbs-rp1-circles
- T-yamabe-analysis (round 3): closed. Rellich–Kondrachov is proved on the manifold with the round-1 statement (RellichManifold.lean, sorry-free). Audit minor.
- T-yamabe-integrate-r3 (master, by a Lean agent): closed. Rellich is rewired in place of the round-1 sorry, and the lem:positivity chain rests on the standard axioms ([IsFiniteMeasure μ] dropped, a strengthening). The Yamabe scaffold has one sorry left, trace_compact, unused. The § 6 marks wait only on OQ-93; the chain graduates once trace_compact leaves Trace.lean.
- T-bbs-rp1-circles: closed, strict. bbsdef:circle_data_point_structure marked; G̃ and the real angle built. Readings in OQ-113. Audit major (a false orientation claim in prose), fixed in one round; re-audit minor.
- Promoted from planned (all dependencies done): T-yamabe-analysis, T-bbs-rp1-circles.
- gates: lean-yamabe ✓, lean-gx ✓, roadmap ✓, registers ✓, atlas ✓, hub: no new red
- commits: 0554c47 72dfea8 4d17421 460791d e3220f0 07617c2 [+ roadmap/atlas/journal]
- wall time: 01:10–02:15 UTC; agents in parallel: 2 closers + 1 integration agent, 4 audits
- next: T-yamabe-trace-compact (now unblocked; it frees the scaffold chain to graduate), T-3p1-theorem-m-theta and T-bbs-layer-home (after rp1-circles; the angle waits on OQ-113), T-hub-paper-attribute. A planning run is due (rule 2, five iterations at the next one).

## 2026-11-23 02:45 · plan (rule 2: five iterations since the last planner run)
- roadmap-planner: 170 → 175 targets (6 added, 10 changed), `check` passes.
  - Added:
    - T-yamabe-graduate-analysis (master, exclusive): trace_compact moves to its own scaffold file, and the nine sorry-free modules go to strict;
    - T-bbs-i-pm, T-bbs-photon-circles (§ 5.1, the missing layer for M-theta and OQ-113 (b)), T-3p1-funnel-gtilde (Lemma F's G̃ half; (N) carried) and T-bbs-hs-singularities (planned);
    - T-atlas-tex-text-macros (builder: the benzecri \bzcf raw in the panel).
  - T-perf-star-n is ready (no dependency on the cap that broke thm:star3, [r]). T-perf-poincare now waits on T-yamabe-graduate-analysis, since the strict perforated modules cannot import the scaffold's RellichProp. T-3p1-theorem-m-theta adds bbsrem:causally_regular_hs_sphere_containing and depends on T-bbs-photon-circles. T-bbs-layer-home is re-scoped (several dispatches).
- No new question for the author.
- next: a wave of T-yamabe-graduate-analysis (exclusive in lean-yamabe), T-bbs-i-pm, T-bbs-photon-circles, T-3p1-funnel-gtilde (lean-gx) and the builder's T-atlas-tex-text-macros.

## 2026-11-23 04:10 · wave of 4 · T-yamabe-graduate-analysis, T-bbs-i-pm, T-bbs-photon-circles, T-3p1-funnel-gtilde
- T-yamabe-graduate-analysis (master, by a Lean agent): closed. The nine sorry-free § 6 modules are strict (lean-yamabe: strict 20 files, 0 sorry), and trace_compact sits alone in the scaffold. T-perf-poincare is unblocked.
- T-bbs-i-pm: closed, strict. The developing map of a (Γ_p, ℓ(p))-circle; lies_domain marked; the other two rows partial. Finding: l.828–833's tangent directions (l.835–836, l.844 false as printed). OQ-116. Audit minor.
- T-bbs-photon-circles: closed, strict (research). PSL(2,ℝ) ≃ SO₀(1,2), ℝP¹ ≃ ∂ℍ²₊, photon-circle ℝP¹-structures, ι_L. OQ-117. Audit minor.
- T-3p1-funnel-gtilde: closed (research, kept in the scaffold for the author). Lemma F's G̃ half from N9; (F4) fails at a = 0 under OQ-113 (d). Audit minor.
- gates: lean-yamabe ✓, lean-gx ✓, roadmap ✓, registers ✓, atlas ✓, hub (see the gates line)
- commits: 9fbefdd 117bce5 b5ea22c 7706e0d [+ roadmap/atlas/journal]
- wall time: 02:40–04:10 UTC; agents in parallel: 3 closers + 1 graduation agent, 4 audits
- next: T-perf-poincare, T-perf-star-n, T-yamabe-trace-compact (lean-yamabe); T-3p1-theorem-m-theta (after photon circles); the builder (T-atlas-tex-text-macros, overlay refresh) is due.

## 2026-11-23 05:25 · wave of 6 · T-yamabe-trace-compact, T-perf-poincare, T-perf-star-n, T-atlas-overlay-refresh, T-3p1-theorem-m-theta, T-bbs-hs-singularities
- T-yamabe-trace-compact: closed, strict. No sorry is left in lean-yamabe; the § 6 marks wait on OQ-93. Audit minor.
- T-perf-poincare: closed, strict (λ₁ ∈ (0,∞), MeanPoincare, a finite C_SP). The companion rows blocked on it now name OQ-109–112. Audit minor.
- T-perf-star-n: closed, strict. prop:starN under OQ-118's readings (Ã, c_q); lem:elem marked. Audit minor.
- T-atlas-overlay-refresh (builder, standing): Lean edges refreshed for lean-gx and lean-yamabe (f490811); back to ready.
- T-3p1-theorem-m-theta: closed (research, kept in the scaffold for the author). Θ₋ = Θ₊ for every regular de Sitter annulus with no named hypothesis. bbsrem:causally_regular_hs_sphere_containing is partial: proved under IsIotaPrime for every Θ, and with no hypothesis when Θ₋ > 0. OQ-119. Audit minor (two docstrings fixed; a duplicate lemma left for a cleanup).
- T-bbs-hs-singularities: partial, done for this dispatch. 10 tagged sorrys in the scaffold. bbsrem:previous_section_observed_only is partial and unmarked, its three assertions proved under readings. Finding: l.794–800 need « with non-trivial holonomy ». OQ-120. Audit round 1 major (a false time-like clause in a paper finding), fixed; round 2 minor. Its evidence names the four-part split for the planner.
- Ledger: an unmarked row whose extra_lean_files include a strict file reads as strict/closed. The two partial bbs rows now carry scaffold/partial overrides (4399232).
- gates: lean-yamabe ✓, lean-gx ✓, roadmap ✓, registers ✓, atlas ✓, hub: make -k check rc 0, no new red
- commits: 3b71ab0 c99dc29 106f726 f490811 4211879 59052ae 4399232 [+ roadmap/atlas/journal]
- wall time: 03:53–05:25 UTC; agents in parallel: 5 closers + 1 builder, 7 audits (one fix round)
- New questions for the author: OQ-119 (Θ = 0 without ι'_L as a target? the remark's bucket D scope; « degree included » at Θ = 0) and OQ-120 (« isomorphic » with the same p; « holonomy ⟨g⟩ » in G̃; positive/negative in l.915's form).
- next: only one ready closer target is left (T-ett-gluing-causality, lean-causal, /ett-programme's package), so the next iteration plans: split T-bbs-hs-singularities along its four groups and refill the lean-gx and lean-yamabe queues.

## 2026-11-23 05:55 · plan (rule 2: no dispatchable ready closer target outside lean-causal)
- roadmap-planner: 175 → 192 targets (17 added, 3 changed); roadmap check ✓.
- T-bbs-hs-singularities' 10 sorrys split:
  - wave A, three new upstream files, ready in parallel: T-bbs-psl2-normal-forms, T-bbs-quotient-circle, T-bbs-gammap-elements;
  - then T-bbs-hs-remark-existence (closes bbsrem:previous_section_observed_only modulo OQ-120), then T-bbs-hs-link-types (the file sorry-free);
  - then T-bbs-remark-readings (proves both readings of OQ-120 (a) and (c)) and T-bbs-hs-graduate (master, exclusive).
- The next BBS layer:
  - ready: T-bbs-hs-suspension (bbsdef:singular_hs_surface_oriented_surface, mark on OQ-104);
  - planned: T-bbs-p-p, T-bbs-classising-types, T-bbs-degk, T-bbs-positive-hs-surface, T-bbs-hcausal;
  - T-bbs-layer-home narrowed to the AdS half; T-3p1-theorem-g now depends on positive and causal HS-spheres.
- T-bbs-curation-blockers (master, ready): 57 bbs rows still name BBS-Q1, which DEC-192 ruled.
- lean-yamabe:
  - T-yamabe-thm-lower-bound planned → ready (thm:main's Lean is already strict; the instance waits on OQ-109, 111, 118);
  - T-yamabe-poincare-binder (master cleanup: the redundant [IsFiniteMeasure], confirmed by AUDIT-1 of T-perf-poincare).
- lean-gx cleanup: T-gx-mtheta-dedupe. No photon-circle target is needed: isPhotonCircle_bdMinus/bdPlus and modelAnnulus already show DSAnnulus is not vacuous.
- lean-benzecri: only T-bz-chapter3 is open (bzthm:intro_C waits on it).
- New question for the author: T-bbs-q8 (needs-ruling, BBS-Q8, REVIEW §F item 8). The rows on singular AdS spacetimes in § 3.4–3.6 need a suspension into AdS₃. Build it hard-wired to AdS₃ as printed, or as one κ-family (AdS₃ at κ = −1, flat E^{1,2} at κ = 0)?
- next: a wave of T-bbs-psl2-normal-forms, T-bbs-quotient-circle, T-bbs-gammap-elements (lean-gx) and T-yamabe-thm-lower-bound (lean-yamabe), with the master targets T-ett-apply-rulings (when lean-causal is idle) and T-bbs-curation-blockers. lean-causal waits on /ett-programme.

## 2026-11-23 06:40 · wave of 5 · T-bbs-psl2-normal-forms, T-bbs-quotient-circle, T-bbs-gammap-elements, T-yamabe-thm-lower-bound, T-bbs-curation-blockers
- T-bbs-gammap-elements: closed, strict (GX/BBS/GammaPElements.lean). Single elements of Γ_p: at time-like p, 1, the half-turn or elliptic; at light-like p, parabolic iff ≠ 1. It closes two HSSingularities sorrys once wired. Audit minor (a duplicate of lean-causal's lemma, removed).
- T-bbs-psl2-normal-forms: closed, sorry-free, kept in the scaffold because it imports FunnelGTilde. The hyperbolic, parabolic and elliptic normal forms, which close three HSSingularities sorrys once wired. No paper finding. Audit minor (two docstring points, fixed).
- T-bbs-quotient-circle: closed, strict (GX/BBS/QuotientCircle.lean). J/⟨f⟩ as a (G, X)-circle, with its ℝP¹ and (Γ_p, ℓ(p)) instances; closes exists_rp1Circle_of_ne_one and the construction half of exists_positive_negative once wired. Finding: l.721–722 is false for the trivial subgroup (« non-trivial » is the correction). Audit minor (fixed).
- T-yamabe-thm-lower-bound: closed, strict (Yamabe/LowerBound.lean), thm:lower-bound partial and unmarked. Finding: the theorem needs σ^∂(Σ) ≥ 0, which the companion states and yamabe does not. Audit clean.
- T-bbs-curation-blockers (master): 57 bbs rows re-pointed from the ruled BBS-Q1 (DEC-192) to their current blockers.
- Promoted, their dependencies done: T-bbs-hs-remark-existence and T-perf-cor-yamabe → ready.
- gates: lean-gx ✓ (strict 60 files), lean-yamabe ✓ (strict 25 files), roadmap ✓, registers ✓, atlas ✓, hub: make -k check rc 0, no new red
- commits: 2f27056 2aae116 d7a05bb 7c93c5d 77297c2 a24d992 e392bdc [+ roadmap/atlas/journal]
- wall time: 05:53–06:40 UTC; agents in parallel: 4 closers, 4 audits (no fix round)
- New questions for the author: OQ-121 (yamabe thm:lower-bound: σ^∂ ≥ 0 or T³ only; the weights of the mean; « Yb »), OQ-122 (Γ_p « generated by a parabolic element »; the lift reading of l.748–749), OQ-123 (« translations, i.e. freely and properly discontinuously »; « naturally »).
- next: T-bbs-hs-remark-existence and T-bbs-hs-suspension (lean-gx), T-perf-cor-yamabe (lean-yamabe); the lean-causal targets wait on /ett-programme; the builder (T-atlas-overlay-refresh) is due.

## 2026-11-23 07:45 · wave of 5 · T-bbs-hs-remark-existence, T-bbs-hs-suspension, T-perf-cor-yamabe, T-atlas-tex-text-macros, T-gx-mtheta-dedupe
- T-bbs-hs-remark-existence: closed (scaffold). HSSingularities.lean goes from 10 sorrys to 5, all T-bbs-hs-link-types'. « Does not extend » is proved (exists_positive_negative, exists_rp1Iso_not_isIso). bbsrem:previous_section_observed_only is proved in its readings, with no sorry beneath it, and stays partial and unmarked. OQ-124. Audit minor (orientation disclosed, the question reworded).
- T-bbs-hs-suspension: closed, strict (GX/BBS/HSSuspension.lean, 183 declarations). 𝔢(L) ≃ₜ HS², an HS-surface off its apices, with chart changes in Γ_p via developing data. bbsdef:singular_hs_surface_oriented_surface is partial (OQ-104, OQ-126). Audit minor (fixed at graduation).
- T-perf-cor-yamabe: closed, strict (Yamabe/Perforated/CorYamabe.lean), restated over thm:lower-bound; cor:yamabe partial. Findings: Yb(Σ) = 0 and M are unsupported in either paper. OQ-125. Audit clean.
- T-atlas-tex-text-macros (builder): paper text-mode macros are now expanded outside math (14 statements fixed). New hub gate gate-atlas, with its fixture under tools/fixtures/atlas, wired in by the master.
- T-gx-mtheta-dedupe (master): TheoremMTheta uses the strict eq_of_continuous_intValued.
- Promoted, its dependencies done: T-bbs-hs-link-types → ready.
- gates: lean-gx ✓ (strict 61 files), lean-yamabe ✓ (strict 26 files), roadmap ✓, registers ✓, atlas ✓, hub: make -k check rc 0, gate-atlas green, no new red
- commits: 4cdca6c 361f203 f416687 97ba018 ff939f9 01c849b 0d8a058 [+ roadmap/atlas/journal]
- wall time: 06:38–07:45 UTC; agents in parallel: 3 closers + 1 builder, 4 audits (no fix round)
- New questions for the author: OQ-124 (« same holonomy » in « does not extend »), OQ-125 (cor:yamabe: Yb = 0, M, θ → 1, the O(F) factor), OQ-126 (singular HS-surfaces: « oriented », « HS-isomorphic », independence from the developing data).
- next: T-bbs-hs-link-types (lean-gx; it leaves HSSingularities sorry-free). lean-causal waits on /ett-programme. The lean-gx and lean-yamabe queues are thin after it: a planning run is due soon.

## 2026-11-23 08:25 · wave of 1 · T-bbs-hs-link-types
- T-bbs-hs-link-types: closed. HSSingularities.lean is sorry-free (211 declarations): the arc structure of ℓ(p), the time-like and light-like types through GammaPElements, the degree-0 types at dS² and ∂ℍ²±, and the components of I±. It stays in the scaffold until FunnelGTilde and PSL2NormalForms graduate (T-bbs-hs-graduate). Findings: Misner (l.877–878) is false as printed under OQ-116 (a); the printed closed arc at l.887–888 is never the developed image (OQ-116 (b)). Audit minor (citations, a duplicate, existence marked as argued; fixed).
- Only one target was dispatchable: the other ready closers are in lean-causal, held by /ett-programme. T-hub-paper-attribute was left for the planner, because it adds a LeanLink dependency to every package.
- Promoted, their dependencies done: T-bbs-remark-readings, T-bbs-hs-graduate (master, exclusive), T-bbs-p-p, T-bbs-degk, T-bbs-positive-hs-surface and T-bbs-hcausal → ready.
- gates: lean-gx ✓ (scaffold 3 tagged sorrys, all Troyanov/Thurston), roadmap ✓, atlas ✓, hub: make -k check rc 0, no new red
- commits: 3de13af cbe0e7a [+ roadmap/atlas/journal]
- wall time: 07:44–08:25 UTC; agents: 1 closer, 1 audit
- No new OQ: the findings are evidence for OQ-116 (a) and (b).
- next: a lean-gx wave (T-bbs-p-p, T-bbs-positive-hs-surface, T-bbs-degk or T-bbs-hcausal, at most 3 per package; T-bbs-hs-graduate is exclusive and goes alone). A planning run is due soon (rule 2, five iterations since 05:55): T-hub-paper-attribute's split, and the lean-yamabe and lean-benzecri queues.

## 2026-11-25 10:20 · wave of 4 (resumed) · T-ett-geroch-iii-i, T-bbs-p-p, T-bbs-positive-hs-surface, T-bbs-degk
- Dispatched 2026-11-23 08:26. The author stopped three of its agents at 09:13 (the p_p and degk closers, the Geroch audit), and the loop stopped without integrating. This /atlas-team run resumed the active targets: it re-audited degk and Geroch, had a new closer finish p_p's draft, and integrated all four.
- T-ett-geroch-iii-i (round 2, DEC-148/149): partial.
  - Geroch (iii)⇒(i) needs no quasi-limits. The engine and the causally-open form are sorry-free; the ruled form (DEC-148 alone) rests on one sorry, open (OQ-130 (a)).
  - theo:geroch_sing is sorry-free under DEC-149.
  - Local causal closedness is shown necessary (chronological Minkowski space).
  - AUDIT-2 minor; fixed: the « weakest reading » claim and wording.
- T-bbs-positive-hs-surface: partial (scaffold). IsPositive, SingularHSStructure.IsPositive, coneAngle; a degree-4 circle separates l.915's positivity from l.908–913's. OQ-128. Audit minor.
- T-bbs-degk: partial (scaffold). Degree 2k is the k-sheeted cover of degree 2, and a branched covering of the suspensions, branched at the apices; Γ_p is a one-parameter group. OQ-129. Audit minor.
- T-bbs-p-p: partial (scaffold). The flip 𝔢(L) ≅ 𝔢(L⁻); finding: l.936–937 is false for Misner singularities (opposite chiralities; true under SO(1,2)). OQ-131. Audit minor.
- Seeded for /restate: bbs bbsrem:p_p (its refutation); the restate gate requires the entry (f596d62).
- Rulings applied: DEC-210, T-gfn-ledger → ready. DEC-208 (papers/btz) and DEC-209 (papers/alexandrov, lean-alexandrov) name targets not yet in the roadmap: for the planner. Promoted: T-bbs-classising-types → ready.
- gates: lean-causal ✓, lean-gx ✓ (scaffold 3 tagged sorrys), roadmap ✓, registers ✓, atlas ✓, hub: make -k check rc 0 after the seed
- commits: be0a76e 51f1107 65fbe21 d9791b6 49d0ddb 104b902 f596d62 [+ roadmap/atlas/journal]
- New questions for the author: OQ-128 (positive HS-surfaces: « singularity », the apex, some or every link), OQ-129 (« k-branched cover »), OQ-130 (Geroch: does (iii)⇒(i) hold under DEC-148 alone?), OQ-131 (p_p: moved-p isomorphisms and SO₀(1,2), « the link determines the singularity »).
- next: a planning run is due (rule 2, five iterations since 2026-11-23 05:55). It should create DEC-208's and DEC-209's targets (T-btz-ledger, T-btz-maximal-extension, T-alexandrov-package) and split T-hub-paper-attribute. Ready: T-bbs-classising-types, T-gfn-ledger (master), the BBS hcausal and remark-readings targets, T-bbs-hs-graduate.

## 2026-11-25 · plan · roadmap-planner (rule 2)
- Added 17 targets, changed 3 (roadmap check: 209 targets, all rules hold).
  - DEC-208: T-btz-ledger (master, ready), T-gx-causal-pin-bump (master, ready, exclusive; lean-gx's Causal pin ca2ad78 lacks AbstractDev), T-gx-uniformization-via-btz (planned), T-btz-scope (needs-ruling). The btz close targets wait for the ledger (labels must exist).
  - DEC-209: T-alexandrov-ledger (master, ready), T-alexandrov-package (needs-ruling: DEC-209 vs DEC-211 on a package of its own).
  - T-hub-paper-attribute narrowed to a pilot in lean/; T-hub-paper-attr-curation (planned), T-hub-paper-attr-rollout (needs-ruling).
  - DEC-211/212: T-arch-import-gate, T-arch-multiroot-ledgers (master, ready); T-arch-multiroot-atlas, T-arch-pin-bump-tool (planned).
  - lean-yamabe: T-yamabe-closed-leaves, T-yamabe-boundary-gap, T-yamabe-brown-york (ready), T-yamabe-gap-corollaries (planned). lean-gx: T-bbs-link-remarks (planned).
  - T-bbs-archive → planned (N11 in papers/bbs/NOTES-3+1.md derives N5-4's phase-space claim, [r]; the rest needs journal PDFs from the author). T-bz-chapter3 p9 → p7.
- gates: roadmap ✓, atlas ✓, hub: 2 failures in gate-tests, both papers/gx/certificate/RESTATED.md not rendered — a file held mid-wave by the live /restate lease, not this run's.
- New questions for the author: T-btz-scope (E_{≥0} as printed, or E₀ only), T-alexandrov-package (create lean-alexandrov now, or put it in lean-gx), T-hub-paper-attr-rollout (a lean-paper package outside DEC-211's seven?).
- next: a wave of T-yamabe-closed-leaves, T-yamabe-boundary-gap (lean-yamabe), T-bbs-classising-types, T-bbs-hcausal (lean-gx), with master set-ups T-btz-ledger / T-alexandrov-ledger.

## 2026-11-27 15:20 · wave of 5 · T-ett-gluing-causality, T-yamabe-closed-leaves, T-yamabe-boundary-gap, T-bbs-classising-types, T-gfn-ledger
- Dispatched 2026-11-25 12:52; every closer stopped at the weekly usage limit the same afternoon and was resumed on 2026-11-27 after the reset.
- T-ett-gluing-causality: closed in substance, strict (Causal/GluingCausality.lean), no row marked. DEC-167's GluedCausality = Causality + the hereditary gluing field (OQ-95's reading). prop:GX_espace_temps_topo's uniqueness holds under gluing. Two refutations of the ruling's expectations, audited as faithful: ex:open_subset's first uniqueness is false even under gluing (OQ-107); rem:deux_pushup's « neither implies the other » is false (plain ⇒ push-up on T1). The REPORT carries the strict-refactor plan (for the planner). Audit minor (round 1).
- T-yamabe-closed-leaves: def:yamabe, prop:csc-yamabe partial, strict. Finding: (a)'s uniqueness is false for R ≡ 0 on a disconnected Σ. Audit clean.
- T-yamabe-boundary-gap: def:yamabe-bdry, prop:gap-bdry-nonneg, prop:accel-bdry partial, strict. Findings: EHB undefined for ∂Σ = ∅; σ^∂'s finiteness unstated (standard). Audit minor. Both files defined avgR identically; ClosedLeaves now imports BoundaryGap's.
- T-bbs-classising-types: the link half, sorry-free, scaffold (graduates with HSSingularities). Finding: the printed list of types needs a trivial-holonomy type (degree ≥ 4). Audit minor (line citations).
- T-gfn-ledger (master): papers/gfnbounds, the draft at b83dd0f, 131 statements, closure 96 of 96; curation seeded from the draft's ledger; nine stale decl names in lean/paper-map.json updated.
- Held back: the curation of ett rem:deux_pushup, cexemple:point_transparent and bbs bbsprop:classising. Each becomes a strong restatement candidate, and the ett and bbs registers are held by the live /restate loop. Their Lean is committed; curate them when the registers are free.
- Tooling: the repository crossed git's auto-abbreviation threshold, so every ledger's git_commit grew to 8 digits; tools/ledger.py pins core.abbrev=7 (6e6a83c).
- gates: lean-causal ✓, lean-yamabe ✓, lean-gx ✓, roadmap ✓, registers ✓, atlas ✓, papers-check all green, hub: make -k check rc 0, no new red
- commits: 3f0815d 502be84 3a8e7df 9348fb6 6e6a83c [+ bbs blocker, roadmap/atlas/journal]
- wall time: 2026-11-25 12:51–13:25 and 2026-11-27 14:17–15:20 UTC; agents in parallel: 4 closers, 4 audits (one fix round)
- New questions for the author: OQ-132 (Yamabe § 2: Σ connected? σ(Σ), the uniqueness reading), OQ-133 (Yamabe § 3: the φ class, σ^∂, ∂Σ ≠ ∅ for EHB), OQ-134 (ex:open_subset under the M-only gluing form), OQ-135 (bbsprop:classising: the trivial-holonomy type, line types, occurrence, isomorphism notion).
- next: a planning run should add the strict gluing refactor of lean-causal (after OQ-95/OQ-96). Ready: T-yamabe-brown-york, T-bbs-hcausal, T-bbs-remark-readings, T-ett-plainness-models; master T-btz-ledger, T-alexandrov-ledger, T-gx-causal-pin-bump; the builder T-atlas-overlay-refresh is due.

## 2026-11-27 16:00 · wave of 5 · T-ett-plainness-models, T-yamabe-brown-york, T-bbs-remark-readings, T-bbs-hcausal, T-btz-ledger
- T-ett-plainness-models: prop:K_calcul CERTIFIED (Causal.PlainnessModels.K_calcul, strict): the printed route through causal plainness (DEC-168), every reading ruled. cor:K_lorentzien proved over a new layer-3 model, locally Lipschitz Lorentzian metrics (push-up, plainness, absolute minimality), unmarked: OQ-136. Audit minor.
- T-yamabe-brown-york: def:reference, prop:brown-york partial, strict. Finding: the Schwarzschild clause holds at N = 3 only (Tangherlini: 2m/(N−1)). Audit minor, one fix round: the reference embedding was trivially inhabited; strengthened with an area clause, and SCOPE says it carries area, not shape. OQ-137.
- T-bbs-remark-readings: the remark under both readings of OQ-120 (a)/(c), scaffold, sorry-free; the two positivity forms agree in every degree in the hyperbolic setting (sharpens OQ-128). Audit minor. OQ-138.
- T-bbs-hcausal: partial, scaffold, 3 tagged sorrys (tachyons, trivial holonomy, the degree of an apex link). The Misner CCC and the causal line types are sorry-free. Finding: the « in other words » fails read for non-compact surfaces; recorded as a scope imprecision (audit minor). OQ-139.
- T-btz-ledger (master): papers/btz, 55 statements with btz-prefixed labels; lean-gx's 18 B21 rows anchored, all partial (E₀ only; T-btz-scope). tools/texgraph.py reads « Proofs of Lemmas … » (test added).
- Held back for the restatement register (held by /restate): bbsdef:Hcausal's curation, with the three rows of the previous wave.
- gates: lean-causal ✓, lean-yamabe ✓, lean-gx ✓, roadmap ✓, registers ✓, atlas ✓, papers-check all green, hub: make -k check rc 0, no new red
- commits: b3d3b7c 0b83ff2 5b76222 fe59a20 3270b2a [+ roadmap/atlas/journal]
- wall time: 14:46–16:00 UTC; agents in parallel: 4 closers, 4 audits, one fix round
- New questions for the author: OQ-136 (« Lorentzian manifold » = locally Lipschitz?), OQ-137 (Brown–York readings; Schwarzschild for N ≠ 3), OQ-138 (the remark's readings), OQ-139 (Hcausal readings, the scope of « in other words »).
- next: the builder T-atlas-overlay-refresh (due); planner: DEC-208's btz close targets now that papers/btz exists, and the lean-causal gluing refactor. Ready master: T-alexandrov-ledger, T-gx-causal-pin-bump, T-arch-*.

## 2026-11-27 16:20 · plan · roadmap-planner (rule 2: no ready closer left)
- 22 targets added, 2 promoted, 1 refined (roadmap check: 232 targets, all rules hold).
  - papers/btz (DEC-208), all E₀-scoped: T-btz-curation-existing (master, ready), T-btz-embeddings, T-btz-reg-complete, T-btz-blunt-spear (closers, ready); T-btz-pgcd → T-btz-ppcm-hausdorff → T-btz-ppcm → T-btz-maximal-extension (with T-gx-causal-pin-bump) → T-btz-common-reg, T-btz-cauchy-spear → T-btz-cauchy-conservation, T-btz-headline (planned). T-gx-uniformization-via-btz now depends on T-btz-maximal-extension and T-btz-reg-complete.
  - Gluing refactor: its split lives in programme/roadmap.toml (T-abs-gluing-*, /ett-programme's, behind OQ-95/OQ-96); hub follow-ups T-ett-gluing-curation and T-gx-causal-gluing-bump (blocked on OQ-95).
  - lean-gx: T-bbs-hcausal-tachyons (ready), T-bbs-hcausal-apex-degree (blocked, OQ-139). lean-yamabe: T-yamabe-conformal-gap (ready). Promoted: T-yamabe-gap-corollaries, T-bbs-link-remarks.
  - T-restate-held-curation (master): the four held rows, once /restate frees the ett and bbs registers.
  - Architecture: T-arch-rename-tool, T-arch-package-leases (ready), T-arch-move-window (planned). GFN: T-gfn-appendix-scope (needs-ruling), T-gfn-finit-elementary (planned).
- lean-causal has no ready /atlas-team target: every remaining ETT row waits on an OQ, on the programme's CBG port, or on smooth Lorentzian manifolds.
- New question for the author: T-gfn-appendix-scope (formalize the 23 bucket-B appendix rows of GFN Bounds in lean/, or keep them out of scope as the draft does?).
- gates: roadmap ✓, atlas ✓
- next: a wave of T-btz-embeddings, T-btz-reg-complete, T-bbs-hcausal-tachyons (lean-gx, 3) and T-yamabe-gap-corollaries, T-yamabe-conformal-gap (lean-yamabe), with T-btz-curation-existing (master); the builder T-atlas-overlay-refresh is due.

## 2026-11-27 17:20 · wave of 6 · T-btz-embeddings, T-btz-reg-complete, T-yamabe-gap-corollaries, T-yamabe-conformal-gap, T-atlas-overlay-refresh, T-btz-curation-existing
- T-btz-embeddings: btz § 5's vocabulary, strict and sorry-free (GX.BTZ.Embeddings): BTZ-embeddings and -extensions, the morphism class btzMor in AbstractDev's shape, common sub/over-extensions. Six rows partial (E₀ only). Audit minor (marks, citations; fixed).
- T-btz-reg-complete: Reg M is GH and Cauchy-maximal, sorry-free, without completeness; its Cauchy-completeness is one tagged sorry (infinitely many spears), scaffold. Findings: « applies as is » (l.1571) does not (the compact proof uses finitely many BTZ lines); Σ's acausality in M̄ is not argued. Audit minor.
- T-yamabe-gap-corollaries: cor:gap-nonneg, cor:volume partial, strict; the paper's own chains proved, cited inputs carried. Audit minor (checklist row; fixed). OQ-140.
- T-yamabe-conformal-gap: rem:conformal-gap partial, strict; hypothesis-free on the manifold reading. Its l.423 « finding » is imprecise wording, true in context (audit minor). OQ-141.
- T-atlas-overlay-refresh (builder): overlay refreshed for lean-causal, lean-benzecri and lean/ (gfnbounds' first edges); block titles without raw TeX; blocks in ledger order. Back to ready: lean-gx and lean-yamabe still to refresh.
- T-btz-curation-existing (master): six btz rows anchored on lean-gx's E₀ Lean; the btz ledger now has 31 of 55 rows Lean-stated.
- gates: lean-yamabe ✓, lean-gx ✓, roadmap ✓, registers ✓, atlas ✓ (twice, identical), papers-check all green, hub: make -k check rc 0, no new red
- commits: 2e601b3 f03ec37 749b441 1fac0f5 4c3a0d8 [+ roadmap/atlas/journal]
- wall time: 15:45–17:20 UTC; agents in parallel: 4 closers + 1 builder, 4 audits
- New questions for the author: OQ-140 (gap corollaries' readings), OQ-141 (rem:conformal-gap's scope), OQ-142 (btz § 5: a.e. morphisms, connected carriers, over-extension morphisms, Cauchy-complete).
- next: T-btz-blunt-spear, T-bbs-hcausal-tachyons, T-bbs-link-remarks (lean-gx) and the builder for lean-gx/lean-yamabe; lean-yamabe's queue is empty again, so a planning run follows soon.

## 2026-11-27 18:30 · wave of 4 · T-btz-blunt-spear, T-bbs-hcausal-tachyons, T-bbs-link-remarks, T-atlas-overlay-refresh
- T-btz-blunt-spear: btzdef:blunt_spear_neighborhood sorry-free; the lemma's core sorry-free with two facts the paper uses implicitly (null rays without endpoints), its paper form on two tagged sorrys. Finding: l.721's « essentially the same » does not transfer. Audit minor, one fix round (the chart quantifier). OQ-143.
- T-bbs-hcausal-tachyons: the two HSCausal sorrys closed, both statements true: no CCC for tachyons (every degree) or trivial holonomy, proved on the covering; 𝔢(L) has a CCC iff L is Misner. One sorry left (apex-link degree). Audit clean.
- T-bbs-link-remarks: both remarks sorry-free. AUDIT-1 major: the cuttachyon2 « error » depended on the holonomy sign convention, and an AdS support claim was wrong. After one round the finding is convention-free (the two printed clauses cannot both hold under any single gluing rule); AUDIT-2 minor. OQ-144.
- T-atlas-overlay-refresh (builder): lean-yamabe's overlay (yamabe 31 → 45 edges, perforated 25 → 30). Back to ready for lean-gx.
- Held for the restatement register (/restate): the bbs rows bbsdef:Hcausal, bbsrem:cuttachyon2, bbsrem:however_no_positive_negative (blockers updated); btz's rows curated.
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓, papers-check all green, hub: make -k check rc 0, no new red
- commits: df63ad2 a1c3971 eb5a115 [+ roadmap/atlas/journal]
- wall time: 16:15–18:30 UTC; agents in parallel: 3 closers + 1 builder, 5 audits, two fix rounds
- New questions for the author: OQ-143 (the blunt-spear readings; an ordering at l.1601–1604), OQ-144 (which holonomy sign convention is of record; it decides cuttachyon2 and may bear on HSPositive's signs).
- next: no ready closer target is left besides the builder: a planning run (rule 2).

## 2026-11-27 18:45 · plan · roadmap-planner (rule 2)
- 9 targets added, 1 promoted, 2 refined (roadmap check: 241 targets, all rules hold).
  - Promoted: T-btz-pgcd → ready (T-btz-embeddings done).
  - From today's tagged sorrys (btz, lean-gx, E₀): T-btz-blunt-vertical-ray (ready; sectorChartBTZ in the a.e. atlas first), T-btz-blunt-infall-ray (planned); T-btz-spear-family (ready) → T-btz-reg-complete-cauchy → T-btz-reg-complete-length (planned), the three steps of RegComplete's sorry.
  - T-gx-btz-cleanup (master, exclusive, p8): E0Pushout's ι₂ field (drop the copied block), one continuous_of_isE0Mor, CutGlue onto DSLe.
  - T-perf-capacity-remarks (lean-yamabe, ready): perforated rem:connected, rem:tight, rem:dichotomy. T-yamabe-perf-triage (master): bucket and blocker for the untriaged yamabe/perforated rows.
  - T-bbs-cheminsing (lean-gx, ready): bbsrem:masspositive, bbsrem:cheminsing, under both holonomy conventions (OQ-144 open).
  - Refined: T-btz-cauchy-conservation now depends on T-btz-reg-complete-length; T-3p1-theorem-g stays planned (OQ-113, wave W4).
- /ett-programme holds lean-causal; nothing here needs it.
- No new question for the author.
- gates: roadmap ✓, atlas ✓
- next: T-btz-pgcd, T-btz-blunt-vertical-ray, T-btz-spear-family (lean-gx), T-perf-capacity-remarks (lean-yamabe), masters T-yamabe-perf-triage; the builder for lean-gx after the wave.

## 2026-11-27 19:30 · wave of 6 · T-btz-pgcd, T-btz-blunt-vertical-ray, T-btz-spear-family, T-perf-capacity-remarks, T-yamabe-perf-triage, T-atlas-overlay-refresh
- T-btz-pgcd: a maximal common sub-BTZ-extension exists (sorry-free, no GH needed); the domain's GH is one tagged sorry. Findings: injectivity needs only Hausdorff; « by construction maximal » (l.1376) needs the open sorry. Audit clean. OQ-146.
- T-btz-blunt-vertical-ray: GX.BTZ.SectorAtlas (strict: sector charts in the maximal a.e. atlas) closes the vertical ray; one blunt-spear sorry left. Audit clean.
- T-btz-spear-family: step (1) of Reg M's completeness, sorry-free: a locally finite disjoint spear family. Finding: the paper asserts it from the compact case. Audit minor (copied strict lemmas, for T-gx-btz-cleanup).
- T-perf-capacity-remarks: rem:connected, rem:tight, rem:dichotomy strict and partial. rem:tight's third clause (l.569–570) holds only when cap* = cap_D, refuted on a three-point model; rem:connected's title is imprecise. Audit minor. OQ-147. rem:connected and rem:tight wait for the perforated restatement register (/restate).
- T-yamabe-perf-triage (master): every yamabe and perforated row bucketed.
- T-atlas-overlay-refresh (builder): lean-gx refreshed, btz's first edges (34 of 55 labels with Lean).
- OQ-145 was taken by /ett-programme during the wave; this wave's btz row is OQ-146.
- gates: lean-gx ✓, lean-yamabe ✓, roadmap ✓, registers ✓, atlas ✓, papers-check green, hub: make -k check rc 0, no new red
- commits: 48cf838 789fe25 f1f3b04 86be42e 98d4ea6 [+ roadmap/atlas/journal]
- wall time: 17:08–19:30 UTC; agents in parallel: 4 closers + 1 builder, 4 audits
- New questions for the author: OQ-146 (btz pgcd: which M₁ ∧ M₂ is of record), OQ-147 (perforated remarks' readings; rem:tight's third clause).
- next: see `roadmap.py wave`.

## 2026-11-27 19:50 · plan · roadmap-planner (rule 2)
- Promoted: T-btz-blunt-infall-ray, T-btz-reg-complete-cauchy, T-btz-ppcm-hausdorff → ready. T-gx-btz-cleanup p8 → p6 (it gains the spear-family copies; three lean-gx closers build on what it changes, so it goes first); T-gx-causal-pin-bump p7 → p8; T-btz-ppcm depends on the cleanup.
- Added: T-btz-pgcd-dom-gh (planned; closing it makes OQ-146 (b) moot), T-btz-isom-e0 (ready), T-bbs-positive-mass (ready), T-bbs-informal-triage (master, waits for /restate's bbs register). roadmap check: 245 targets.
- Exhaustion: lean-yamabe and perforated are exhausted for /atlas-team (everything left waits on OQ-93, OQ-109, OQ-111, T-perf-scope, T-perf-dilute-limit); gx is essentially done; lean-gx continues on the btz chain, but every btz row stays partial until T-btz-scope rules.
- Rulings that block the most rows: T-btz-scope (55 btz rows), T-bbs-q8 (34 bbs), ETT OQ-34/35/18/82 (30–37 each), T-gfn-appendix-scope (23), OQ-93 (21 yamabe/perforated), T-perf-scope (8), OQ-142 (7).
- gates: roadmap ✓, atlas ✓
- next: T-gx-btz-cleanup (exclusive in lean-gx) first, then the lean-gx closers (ppcm-hausdorff, reg-complete-cauchy, infall-ray, cheminsing, isom-e0, positive-mass).

## 2026-11-27 20:40 · wave of 2 · T-gx-btz-cleanup, T-atlas-overlay-refresh
- T-gx-btz-cleanup (master, exclusive, executed by a closer): E0Pushout records its ι₂ E₀-morphism; one continuity lemma for E₀-morphisms; the strict spear-surgery lemmas take IsCauchySurface + RimC1 and their scaffold copies are gone; CutGlue bridged to DSLe by Iff.rfl (merging the definitions is left to graduation, since HSLinkRemarks must not import HSCausal's sorry). −197 scaffold lines, behaviour-preserving. Audit minor (kb/0152, updated).
- T-atlas-overlay-refresh (builder): lean-yamabe's overlay after Yamabe.CapacityRemarks; the perforated hub entry corrected. lean-gx's overlay is due again after the clean-up.
- The closer left a self-matching `pgrep "lake build GX"` wait loop running in lean-gx until its 50-minute timeout; the master's kill was refused by the permission classifier. Harmless, but `pgrep` build checks in lean-gx read busy until it expires.
- gates: lean-gx ✓, roadmap ✓, atlas ✓, papers-check green, hub: make -k check rc 0, no new red
- commits: be9a077 8dc8637 b25dd0d [+ roadmap/atlas/journal]
- next: the lean-gx closers (T-btz-ppcm-hausdorff, T-btz-reg-complete-cauchy, T-btz-blunt-infall-ray, T-bbs-cheminsing, T-btz-isom-e0, T-bbs-positive-mass; three per wave).

## 2026-11-27 22:00 · wave of 3 · T-btz-ppcm-hausdorff, T-btz-reg-complete-cauchy, T-btz-blunt-infall-ray
- T-btz-ppcm-hausdorff: the Hausdorff half of btzprop:ppcm, sorry-free; the maximal domain is GH, so btzprop:pgcd's full form holds sorry-free with fewer hypotheses (T-btz-pgcd-dom-gh is closed in substance; only a file move remains, since PpcmHausdorff imports Pgcd). Findings: two typos (l.1430, l.1439), unproved steps bypassed, pgcd's maximality rests on ppcm's third bullet. Audit clean. OQ-148.
- T-btz-reg-complete-cauchy: step (2) of Reg M's completeness, sorry-free, with infinitely many spears, needing only M GH and S Cauchy. Audit minor.
- T-btz-blunt-infall-ray: the blunt-spear lemma sorry-free in the paper's form; GX.BTZ.BluntSpear graduated to strict. The unrestricted auxiliary was false for R ≤ 0 and is deleted (its refutation kept). Audit minor.
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓, papers-check green; hub: make -k check rc 2, one new red, gate-tests' test_shipped_rules_and_tests_are_generated: lean-causal/Causal/Ladder/Test.lean is stale against programme/ladder.toml, both uncommitted /ett-programme work in progress under its live lease (lean-causal, programme). This wave touched neither path; the master's script pushed before reading the gate's verdict, and this line corrects the first version of the entry.
- commits: e49f488 f4490bd [+ roadmap/atlas/journal]
- wall time: 18:35–22:00 UTC; agents in parallel: 3 closers, 3 audits
- New question for the author: OQ-148 (ppcm's readings; two typos and two unproved steps of the printed proof).
- next: T-bbs-cheminsing, T-btz-isom-e0, T-bbs-positive-mass (lean-gx), T-btz-reg-complete-length, T-btz-ppcm; T-btz-pgcd-dom-gh can be closed by moving globallyHyperbolicOn_maxDom below Pgcd.

## 2026-11-27 23:30 · wave of 3 · T-btz-ppcm, T-btz-pgcd-dom-gh, T-btz-reg-complete-length
- T-btz-ppcm: btzprop:ppcm proved for E₀-manifolds, sorry-free (GX.BTZ.Ppcm): the glued M₁ ∨ M₂ is an E₀-manifold, globally hyperbolic, minimal among all common over-extensions and unique under both readings of « minimal ». Findings: l.1417–1419 unproved, « minimal » undefined; a needless case split; M₀ GH unused. Audit minor (one round). OQ-149.
- T-btz-pgcd-dom-gh: Pgcd's sorry gone (the chart step moved to GX.BTZ.ExtChart; every declaration keeps name and type). The chain ExtChart → Pgcd → PpcmHausdorff → Ppcm graduated to strict. Audit clean.
- T-btz-reg-complete-length: the import cycle broken; Reg M's completeness down to one sharper sorry (a tail of a Cauchy sequence of Σ* in a compact of M). Findings: « as is » fails exactly across infinitely many spears; summable radii avoid a uniform constant. Audit minor (~950 copied lines to clean up).
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓, papers-check btz green; hub: make -k check rc 2, new red papers-check papers/ett (cor:massA_cac: Causal.ChartIso.curveOn_symm not found) — lean-causal is held and being edited by /ett-programme (uncommitted), and this wave touched no lean-causal or ett path. Verdict read before the push.
- commits: c1e4234 d6d607c [+ roadmap/atlas/journal]
- wall time: 19:13–23:30 UTC; agents in parallel: 3 closers, 3 audits, one fix round
- New question for the author: OQ-149 (ppcm's « minimal » and « unique »: which reading is of record).
- btz now: pgcd and ppcm proved for E₀; maximal-extension waits on T-gx-causal-pin-bump; every row partial until T-btz-scope.
- next: T-gx-causal-pin-bump (master, exclusive), then T-btz-maximal-extension; T-bbs-cheminsing, T-btz-isom-e0, T-bbs-positive-mass.

## 2026-11-28 00:10 · wave of 1 · T-gx-causal-pin-bump
- T-gx-causal-pin-bump (master, exclusive, executed by a closer): lean-gx's Causal requirement moved from ca2ad78 to 51cbb00 (the last committed lean-causal). Nothing broke; Causal.AbstractDev and the E_α models now import in lean-gx, which opens DEC-208's route for T-btz-maximal-extension.
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub: the first make -k check failed test_no_model_in_gates because papers/ett was mid-edit by /ett-programme; rerun rc 0, no new red (verdict read before the push).
- commits: c1d9a45 da1354c [+ roadmap/atlas/journal]
- next: T-btz-maximal-extension, then T-bbs-cheminsing, T-btz-isom-e0, T-bbs-positive-mass (lean-gx).

## 2026-11-28 02:00 · wave of 3 · T-btz-maximal-extension, T-btz-isom-e0, T-bbs-cheminsing
- T-btz-maximal-extension: the maximal BTZ-extension for E₀ (btzthm:BTZ_ext and its two restatements), as an instance of Causal.AbstractDev (DEC-208), sorry-free given the named cited input RichardsInput (Richards' theorem and two uncited steps). Maximal, inextensible, universal, unique up to equivalence over M. Audit minor. OQ-150.
- T-btz-isom-e0: btzprop:isom's global form and two corollaries at E₀, strict; e0Groupoid excludes the reflection. The « isometries » and l.459 findings reworded as an imprecise wording and a terse mutatis mutandis (audit minor).
- T-bbs-cheminsing: masspositive and the cheminsing deformation, scaffold; the light-like and space-like members are positive only in the gluing-map convention — evidence for OQ-144 (OQ-151). Curation waits on the bbs register (/restate).
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓, papers-check green, hub: make -k check rc 0, no new red (verdict read before the push)
- commits: dc54daa a3a3e53 [+ roadmap/atlas/journal]
- wall time: 20:02–02:00 UTC; agents in parallel: 3 closers, 3 audits
- New questions for the author: OQ-150 (btz § 5.3 and § 2 readings: connected M; how to report a row on a named cited input; « isometries »), OQ-151 (bbs: the cheminsing evidence for OQ-144).
- btz now: every row anchored in Lean through § 5 (pgcd, ppcm, the maximal extension), all partial until T-btz-scope.
- next: T-bbs-positive-mass (lean-gx); a planning run for the btz Cauchy-conservation chain and the remaining queues.

## 2026-11-28 02:20 · plan · roadmap-planner (rule 2)
- 14 targets added, 2 promoted, 4 refined (roadmap check: 259 targets).
  - Promoted: T-btz-common-reg, T-btz-cauchy-spear (neither needs RichardsInput).
  - RegCompleteLength's last sorry: T-btz-length-compare (ready) → T-btz-reg-complete-tail (planned).
  - RichardsInput: T-btz-line-structure (ready; sing₀ closed, each line an (ℝ,ℝ)-translation structure, second countable) → T-btz-richards-split (planned; the input shrinks to « countably many lines »).
  - Headline split: T-btz-admissible (ready), T-btz-hol-map, T-btz-surj-develop, T-btz-surj-spear, T-btz-surjective (planned); T-btz-headline keeps the assembly.
  - Clean-ups: T-btz-reg-complete-graduate (planned), T-btz-gluing-dedupe (ready, p10), T-bbs-cheminsing-tidy (ready).
  - Questions as needs-ruling targets: T-btz-headline-repr, T-bbs-w4-externals.
- Outside btz, lean-gx is nearly exhausted for /atlas-team: everything else waits on T-bbs-q8, OQ-139, OQ-144/151 or T-bbs-w4-externals.
- Rulings that block the most rows: T-btz-scope (55 btz), OQ-34 (37 ett), OQ-35 (35), T-bbs-q8 (34 bbs), OQ-18 (31), OQ-82 (30), OQ-93 (21), T-perf-scope (8), OQ-142 (7), OQ-150 (6).
- New questions for the author: T-btz-headline-repr (the Teichmüller and moduli readings of btzthm:princ, with Goldman–Troyanov–Hulin a named cited input), T-bbs-w4-externals (Poincaré–Hopf, Poincaré–Bendixson and the classification of compact surfaces with boundary as named cited inputs for BBS § 5).
- gates: roadmap ✓, atlas ✓
- next: T-btz-length-compare, T-btz-common-reg, T-btz-cauchy-spear (lean-gx), with the builder for lean-gx after the wave.

## 2026-11-28 04:00 · wave of 3 · T-btz-length-compare, T-btz-common-reg, T-btz-cauchy-spear
- T-btz-length-compare: the tool for Reg M's last sorry, sorry-free: the two length systems are the same chart at common points; rim arcs have length exactly R|Δφ|. Audit minor (docstrings). T-btz-reg-complete-tail promoted to ready.
- T-btz-common-reg: btzcor:common_reg sorry-free with no RichardsInput (uniqueness of the maximal extension), stronger than printed. Audit clean.
- T-btz-cauchy-spear: Step 1 of btzthm:BTZ_Cauchy-completness assembled, two tagged sorrys. AUDIT-1 major: a finding (lines of M₁ vs M₂) was wrong; reworded as a notational slip in one round; AUDIT-2 clean. OQ-152.
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓, papers-check green, hub: make -k check rc 0, no new red (verdict read before the push)
- commits: f48fe4f c50d506 [+ roadmap/atlas/journal]
- wall time: 21:00–04:00 UTC; agents in parallel: 3 closers, 4 audits, one fix round
- New question for the author: OQ-152 (common_reg and Step 1 readings).
- btz: 42 of 55 rows Lean-stated, all partial until T-btz-scope.
- next: T-btz-reg-complete-tail, T-btz-line-structure, T-btz-admissible, T-bbs-positive-mass, T-bbs-cheminsing-tidy (lean-gx); the builder for lean-gx.

## 2026-11-27 22:15 · wave of 3 · T-btz-reg-complete-tail, T-btz-line-structure, T-bbs-positive-mass
- T-btz-reg-complete-tail: the last sorry of btzprop:reg_complete closed (RegCompleteTail; summable radii, spear-by-spear path surgery, completeness of S); prop_reg_complete(') sorry-free for E₀; row partial (T-btz-scope, OQ-142); audit minor (REPORT field, fixed). Stale docstrings in four BTZ scaffold files updated.
- T-btz-line-structure: sing₀ closed with an (ℝ,ℝ)-translation structure, each BTZ line second countable without ambient second countability; RichardsInput ⇔ CountableLinesInput (only Richards and the line-to-puncture injectivity stay cited); btzthm:BTZ_ext and btzcor:manifold_smooth_manifold_singular partial; audit minor (REPORT fields fixed).
- T-bbs-positive-mass: HasPositiveMass defined; for 𝔢(L) the unique simple closed space-like geodesic has length θ, positive mass iff θ < 2π; both rows partial on OQ-153 (new) and T-bbs-q8; audit clean.
- gates: lean-gx ✓, roadmap ✓, atlas ✓, hub: no new red; restate: 0 new candidates (btz, bbs)
- commits: 75532db0 107b21c2 1ea283c6 6cbc6876 (+ statuses)
- wall time: 21:25–22:30; agents in parallel: 3 closers + 3 auditors
- next: T-atlas-overlay-refresh (builder), T-btz-admissible, T-bbs-cheminsing-tidy; T-btz-reg-complete-graduate now unblocked by the tail

## 2026-11-27 23:05 · wave of 3 · T-btz-admissible, T-bbs-cheminsing-tidy, T-atlas-overlay-refresh
- T-btz-admissible: btzdef:tangent_translation_part and btzdef:admissible_representation closed (sorry-free, marked); btzprop:holonomy_globally_hyperbolic_cauchy_compact partial — the holonomy around a BTZ line is parabolic and tangent (sorry-free), the marked form rests on one tagged sorry (Barbot's faithful-and-discrete linear part), T-btz-headline-repr, T-btz-scope; audit minor (2 docstring points, fixed).
- T-bbs-cheminsing-tidy: refutation instances strengthened, elliptic branch inhabited, helpers namespaced; rows stay partial, curation waits on T-restate-held-curation; audit minor (kb names, header; fixed).
- T-atlas-overlay-refresh (builder): lean-gx overlay at 1ea283c (btz 94→124, bbs 37→42 edges), 0 page errors; back to ready, lean-gx due again after this wave.
- gates: lean-gx ✓, roadmap ✓, atlas ✓, hub: one NEW RED gate-tests (test_programme LadderEmit: lean-causal/Causal/Ladder/Test.lean stale against /ett-programme's uncommitted programme/ladder.toml, leased by programme pid 773086; not this wave's)
- commits: 297a3491 52e2d485 c3c98639 ce02aa24 (+ statuses)
- wall time: 22:17–23:05; agents in parallel: 2 closers + builder, 2 auditors
- next: no ready closer target: plan (rule 2); T-btz-reg-complete-graduate (planned, exclusive) awaits the planner

## 2026-11-27 23:20 · plan · roadmap-planner (rule 2)
- added 6 (T-btz-linear-part-faithful, T-btz-surface-group-nonmetabelian, T-btz-spear-union-gh ready; T-btz-cauchy-spear-m0, T-btz-cauchy-step2-surface, T-btz-cauchy-step2-max planned); promoted T-btz-richards-split (re-scoped) and T-btz-reg-complete-graduate (master, exclusive) to ready; refined T-btz-cauchy-conservation (only (ii)⇒(i) unblocked by the tail). No new needs-ruling question.
- gates: roadmap ✓ (265 targets), atlas ✓
- next: T-btz-linear-part-faithful, T-btz-spear-union-gh, T-btz-richards-split (lean-gx)

## 2026-11-27 23:55 · wave of 3 · T-btz-linear-part-faithful, T-btz-spear-union-gh, T-btz-richards-split
- T-btz-linear-part-faithful: Admissible's last sorry closed (AdmissibleLinear: Barbot via lean-causal + π₁ not metabelian; U = 𝐌³ for d = 2); btzprop_holonomy_e0 sorry-free; row partial (E₀, marking a hypothesis); audit minor (2 docstring cells, fixed). The closer built three missing Causal oleans inside lean-gx/.lake/packages/Causal (untracked build products only).
- T-btz-spear-union-gh: globallyHyperbolicOn_union proved (causal convexity + B21 Remark 1); CauchySpear keeps one tagged sorry (bluntSpear_subset_M0, T-btz-cauchy-spear-m0); audit clean.
- T-btz-richards-split: existence form on CountableLinesInput (RichardsSplit); three rows re-pointed; audit minor (docstring, fixed).
- gates: lean-gx ✓, roadmap ✓, atlas ✓, hub: no new red; restate: 0 new candidates
- commits: 726b3f7d 65748641 8af81aea 1a3fc171 (+ statuses)
- wall time: 23:00–23:55; agents in parallel: 3 closers, 3 auditors
- next: T-btz-reg-complete-graduate (master, exclusive), T-btz-surface-group-nonmetabelian, builder refresh

## 2026-11-28 00:15 · wave of 2 · T-btz-surface-group-nonmetabelian, T-atlas-overlay-refresh
- T-btz-surface-group-nonmetabelian: the marked surface group is not metabelian iff 2g−2+s > 0 (surjections onto F₂); btzprop_holonomy_e0_of_euler drops the non-metabelian hypothesis; row partial (E₀, marking); audit clean. The helper name SurfaceGroup.not_isMetabelianGroup made restate read the row as a refutation: kept out of the curated decls (08807ffb).
- T-atlas-overlay-refresh (builder): lean-gx overlay at 8af81ae (btz 124→128 edges), 0 page errors (b5544ced); back to ready.
- gates: lean-gx ✓, roadmap ✓, atlas ✓, hub: no new red after rebuilding bbs and gx ledgers too (7dc94ad1; a lean-gx commit moves all three lean-gx ledgers — rebuild bbs, btz, gx every time)
- commits: b5544ced e9a22339 4ef1fc95 08807ffb 7dc94ad1 (+ statuses)
- wall time: 23:29–00:15; agents in parallel: closer + builder, 1 auditor
- next: T-btz-reg-complete-graduate (master, exclusive in lean-gx) alone in lean-gx

## 2026-11-28 00:45 · wave of 1 · T-btz-reg-complete-graduate (exclusive)
- T-btz-reg-complete-graduate: CompleteCauchy, SpearFamily, RegCompleteCauchy, LengthCompare, RegCompleteTail, RegCompleteLength, RegComplete graduated to GX.BTZ (git mv); the cusp lemmas and the logRad stack stated once over the new strict GX.E0Surgery.LFSpears, both spear families deriving them (RegCompleteLength 1323 → 438 lines; strict +3,496 lines instead of +4,198); sfa_isClosed_cauchy given a general home; no declaration renamed or retyped; audit minor (kb path, a comma; fixed). Not done: RegCompleteCauchy's ~570-line copy of Surgery's G3 (needs a covers field on LFSpears) — for the planner. lean-gx/README's module table lists no BTZ module at all (not touched).
- gates: lean-gx ✓ (strict 0 sorry, 16,201 declarations, standard axioms), roadmap ✓, atlas ✓, hub: no new red; restate: 0 new
- commits: ace864c3 40e93f7f (+ statuses)
- wall time: 23:44–00:45; agents: 1 closer, 1 auditor
- next: no ready closer target left in lean-gx — plan (rule 2)

## 2026-11-28 01:05 · plan · roadmap-planner (rule 2)
- added 9: T-btz-surface-complete-lip, T-btz-cauchy-easy, T-btz-common-reg-iso (ready closers, lean-gx, disjoint new files); T-btz-s5-graduate and T-btz-g3-dedupe (ready masters, exclusive lean-gx); T-btz-informal-triage (ready master); T-gx-readme-btz, T-btz-exists-exactly-one (planned); T-btz-cauchy-regularity (needs-ruling: (i)⇒(iii) of theo:BTZ_Cauchy-completness — conclude the Lipschitz form without the C¹ rim field, or prove a smoothing of Σ₀). Refined T-btz-cauchy-spear-m0, -step2-surface (needs the ruling), -step2-max, -conservation.
- note: at the start of this iteration lean/docs/{COVERAGE,REPO-MAP}.md and repo-map.json were modified by /ett-programme's running hub gate (lib-check regenerates them; it restores them itself); not touched.
- gates: roadmap ✓ (274 targets), atlas ✓
- next: T-btz-surface-complete-lip, T-btz-cauchy-easy, T-btz-common-reg-iso (lean-gx)

## 2026-11-28 01:55 · wave of 3 · T-btz-surface-complete-lip, T-btz-cauchy-easy, T-btz-common-reg-iso
- T-btz-surface-complete-lip: btzlem:surface_complete (ii) for SpacelikeDevelopment graphs, no C¹ (such graphs are locally Lipschitz); the C¹ ⇒ SpacelikeDevelopment bridge open (kb 0251, wanted by T-btz-cauchy-spear-m0); row partial; audit minor (checklist, fixed).
- T-btz-cauchy-easy: (iii) ⇒ (ii) ⇒ (i) of theo:BTZ_Cauchy-completness for E₀, via the flat isometry Reg M ≅ Reg N; open item: « a Cauchy surface gives ETT's GH for E₀-manifolds » (so (ii) need not assume GH); audit minor (checklist, fixed).
- T-btz-common-reg-iso: btzcor:common_reg under both readings of OQ-152 (a); the mark waits only on rulings; audit clean.
- gates: lean-gx ✓, roadmap ✓, atlas ✓, hub: no new red; restate: 0 new
- commits: ad6bba85 899b4718 d4036263 63c093f4 (+ statuses)
- wall time: 00:26–01:55; agents in parallel: 3 closers, 3 auditors
- next: T-btz-s5-graduate / T-btz-g3-dedupe (exclusive masters, lean-gx), builder refresh due; few ready closers — plan soon

## 2026-11-28 01:30 · wave of 2 · T-btz-s5-graduate (exclusive), T-btz-informal-triage
- T-btz-s5-graduate: ten sorry-free btz § 5 modules graduated to GX.BTZ (MaxExtension, CommonReg, CommonRegIso, LineStructure, RichardsSplit, AdmissibleLinear, Admissible, SurfaceGroupNonMetabelian, CauchyEasy, SurfaceCompleteLip); CauchySpear stays (one tagged sorry); no rename (410 constants compared); audit minor. Left for the author/a later target: stale oleans of the 17 moved modules under lean-gx/.lake/build/lib/lean/GXScaffold/BTZ/ (my scripted removal was refused by a safety check; harmless, nothing imports them) and lean-gx/README's module table (T-gx-readme-btz, now unblocked).
- T-btz-informal-triage: two remarks triaged T (curation only).
- Correction to the previous entry: the roadmap commit 9d350bb9 was pushed without its Host/Co-Authored-By trailers (an empty shell variable); not rewritten (no force-push).
- gates: lean-gx ✓ (strict 0 sorry in 86 files), roadmap ✓, atlas ✓, hub: no new red; restate: 0 new
- commits: 9c28ce2d 1030d986 db33a6ea (+ statuses)
- wall time: 00:46–01:30; agents: 1 closer, 1 auditor
- next: T-btz-g3-dedupe (exclusive), T-gx-readme-btz, builder refresh; plan for closers

## 2026-11-28 01:40 · plan · roadmap-planner (rule 2)
- added 5: T-btz-c1-spacelike-development, T-btz-trace-development, T-btz-axis-nolimit (ready closers, lean-gx, disjoint new files); T-btz-trace-complete, T-btz-cauchy-gh-e0 (planned; the latter is not closer-sized: it needs local causal closedness from lean-causal and strong causality, DEC-18). T-gx-readme-btz promoted to ready. T-btz-cauchy-spear-m0 refined (depends on T-btz-trace-complete; the C¹ bridge is off its route). Other packages re-checked: nothing closer-sized without a ruling. No new question.
- gates: roadmap ✓ (279 targets), atlas ✓
- next: T-btz-c1-spacelike-development, T-btz-trace-development, T-btz-axis-nolimit

## 2026-11-28 02:30 · wave of 5 · T-btz-c1-spacelike-development, T-btz-trace-development, T-btz-axis-nolimit, T-atlas-overlay-refresh, T-gx-readme-btz
- T-btz-c1-spacelike-development: the planned bridge is impossible — SpacelikeDevelopment (graphDev g R) ↔ R ≤ 0 (the closed strip's rim is a boundary). So last wave's strict lem_surface_complete_two_lip (T-btz-surface-complete-lip, 899b4718, audited minor) is VACUOUS; its docstring and the btz row are corrected, and it is no longer an anchor. The Lipschitz forms of record are now the scaffold lem_surface_complete_two_lipOn / _unif (non-vacuous, the cusp meets them). New OQ-158 (the reading of « spacelike » for a strip with rim). Audit clean (the major finding was against last wave's lemma). Lesson: an auditor must exhibit an instance of a new theorem's hypotheses, not only call them « not vacuous ».
- T-btz-trace-development: redirected mid-wave to lipOn's hypotheses; the trace of Σ is a SpacelikeDevelopment over the open strip; τS → +∞ modulo completeness (T-btz-trace-complete); audit minor (fixed).
- T-btz-axis-nolimit: no limit along any curve running into the axis (stronger than asked; the planner's « τ convergent » step corrected); audit clean.
- T-atlas-overlay-refresh (builder): lean-gx at 1030d98, 0 page errors (10e65823).
- T-gx-readme-btz (master): README rows for the 27 strict BTZ modules and State line (ff662ac8).
- gates: lean-gx ✓, roadmap ✓, atlas ✓, hub: no new red; restate: 0 new (the not_spacelikeDevelopment_graphDev helper kept out of the curated decls)
- commits: 10e65823 42b8e1d4 a4fa7313 886426e5 ff662ac8 059d8442 (+ statuses)
- wall time: 01:04–02:30; agents in parallel: 3 closers + builder, 3 auditors
- next: T-btz-trace-complete (now unblocked), T-btz-g3-dedupe (exclusive)

## 2026-11-28 02:50 · plan · roadmap-planner (rule 2)
- T-btz-trace-complete promoted to ready, re-scoped onto the corrected route (lipOn, R″ < R), with a named instance of its hypotheses (Sig = {τ = 1/r} in E₀'s regular part) for the auditor to check; reads the same under either answer of OQ-158. T-btz-trace-graduate added (planned, exclusive master). T-btz-cauchy-spear-m0 stays planned (a relative lem_blunt_spear and the « simple analysis » remain). Evidence that still asked for SpacelikeDevelopment (graphDev _ R) corrected on four targets. No new question.
- gates: roadmap ✓ (280 targets), atlas ✓
- next: T-btz-trace-complete (one closer); exclusive masters T-btz-g3-dedupe, T-btz-gluing-dedupe

## 2026-11-28 03:20 · wave of 1 · T-btz-trace-complete
- T-btz-trace-complete: the second half of l.1601 — the trace of a complete spacelike-Lipschitz Σ in a blunt spear tends to +∞ at the axis (sorry-free; no hcomp needed). Non-vacuity checked binder by binder by the audit on the instance Sig = {τ = 1/r} in E₀'s regular part (no Lean term; kb/0011). Audit minor (a line number). Dispatched alone: the planner's run just before found it the only closer-sized target (rule 2 would have planned again for nothing).
- gates: lean-gx ✓, roadmap ✓, atlas ✓, hub: no new red; restate: 0 new
- commits: 32ea593b b55e45b7 (+ statuses)
- wall time: 01:42–03:20; agents: 1 closer, 1 auditor
- next: T-btz-trace-graduate (now unblocked, exclusive master) or T-btz-g3-dedupe / T-btz-gluing-dedupe (exclusive); then plan

## 2026-11-28 03:45 · wave of 1 · T-btz-g3-dedupe (exclusive)
- T-btz-g3-dedupe: Surgery's (G3) section stated once over E0Surgery.LFSpears (covering as a hypothesis, not a field); RegCompleteCauchy 935 → 344 lines; both spear families' lemmas are one-line corollaries; no declaration renamed or retyped; audit clean. Finding for a later target: the finite SurgeryData (G3) lemmas still assume IsE0C1SpacelikeCauchy but use only hS.cauchy. For T-btz-cauchy-step2-max: Σ₀'s cusp can reuse (G3) only if packaged as a SpearSurgeryDatum (the interface listed in the REPORT).
- gates: lean-gx ✓, roadmap ✓, atlas ✓, hub: no new red; restate: 0 new
- commits: 0de1cec8 a73e2ed2 (+ statuses)
- wall time: 02:06–03:45; agents: 1 closer, 1 auditor
- next: T-btz-gluing-dedupe (exclusive), builder refresh; plan (no ready closer)

## 2026-11-28 04:15 · wave of 2 · T-btz-gluing-dedupe (exclusive), T-atlas-overlay-refresh
- T-btz-gluing-dedupe: one gluing lemma (GX.GluingTrans.liftPropOn_glueTransition_pair, new strict GluingTransitions.lean); Ppcm.trans_emb and E0AbsMax.exists_e0Pushout through it; no rename (328 type/body fingerprints identical); audit minor (scratch files deleted). Left for the planner: GX.BTZMax.trans_inj is a third copy (MaxExtension.lean), and CBG.lean's inline core would need the lemma in lean-causal.
- T-atlas-overlay-refresh (builder): lean-gx at 0de1cec (btz both 22→23), 0 page errors (c1e6e23f).
- gates: lean-gx ✓, roadmap ✓, atlas ✓, hub: no new red; restate: 0 new
- commits: c1e6e23f dc003a92 f80535e5 (+ statuses)
- wall time: 02:27–04:15; agents: 1 closer + builder, 1 auditor
- next: plan (no ready closer target; T-btz-trace-graduate planned)

## 2026-11-28 04:40 · plan · roadmap-planner (rule 2)
- No closer-sized target is ready without a ruling. Added T-btz-trans-inj-dedupe (ready, exclusive master); promoted T-btz-trace-graduate (ready, exclusive master). T-btz-cauchy-spear-m0, T-btz-cauchy-step2-max, T-gx-uniformization-via-btz refined, still planned: the first needs the unprinted « Σ₀ Cauchy in N » (l.1603) and has no nameable instance yet; the second needs a weaker cusp structure than SpearSurgeryDatum (Σ₀ only Lipschitz), waiting on T-btz-cauchy-regularity; the third splits into pieces each larger than a dispatch. No new question.
- gates: roadmap ✓ (281 targets), atlas ✓
- next: T-btz-trace-graduate, then T-btz-trans-inj-dedupe (each exclusive in lean-gx)

## 2026-11-28 05:00 · wave of 1 · T-btz-trace-graduate (exclusive)
- T-btz-trace-graduate: AxisNoLimit, C1SpacelikeDev, C1SpacelikeDevLip, TraceDev, TraceComplete graduated to GX.BTZ; no rename (160 constants hashed before/after, identical); not_spacelikeDevelopment_graphDev now a corollary of the iff; the scaffold's BTZ directory holds only CauchySpear; audit clean. Curation and kb paths re-pointed (and three older stale prose paths, 7a405ad3); README State line updated.
- gates: lean-gx ✓ (strict 0 sorry in 92 files, 16,793 declarations), roadmap ✓, atlas ✓, hub: no new red; restate: 0 new
- commits: 6c0da216 b2d61ae8 7a405ad3 (+ statuses)
- wall time: 03:02–05:00; agents: 1 closer, 1 auditor
- next: T-btz-trans-inj-dedupe (exclusive), builder refresh; then idle on rulings (T-btz-scope, T-btz-cauchy-regularity, OQ-158, …)

## 2026-11-28 05:40 · wave of 2 · T-btz-trans-inj-dedupe (exclusive), T-atlas-overlay-refresh
- T-btz-trans-inj-dedupe: GX.BTZMax.trans_inj through the indexed gluing lemma; the third copy deleted; 63 constants unchanged; audit minor (the SCOPE edit of GluingTransitions.lean was the loop's own integration step, committed with it).
- T-atlas-overlay-refresh (builder): lean-gx at 6c0da21, edges unchanged, 0 page errors (70265e2a).
- gates: lean-gx ✓, roadmap ✓, atlas ✓, hub: no new red
- commits: 70265e2a f81c7758 0b175379 (+ statuses)
- wall time: 03:15–05:40; agents: 1 closer + builder, 1 auditor
- lean-gx's btz work is now blocked on rulings (T-btz-scope, T-btz-headline-repr, T-btz-cauchy-regularity, OQ-150, OQ-152, OQ-158) and on the unprinted « Σ₀ Cauchy in N » (l.1603). Remaining dispatchable masters: T-hub-paper-attribute (pilot in lean/), T-bz-chapter3 (transcription). Not dispatchable here: T-ett-apply-rulings (lean-causal held by /ett-programme), T-restate-held-curation (registers held by /restate), T-nonacyclic-source (Overleaf credentials on hyperlolipop).
- next: T-hub-paper-attribute (package lean)

## 2026-11-28 06:20 · wave of 1 · T-hub-paper-attribute (master, lean/)
- T-hub-paper-attribute: LeanLink's @[paper "label"] attribute built in lean/ (GFNBounds/Paper/Attribute.lean, imports only Lean) with the spec's §8 tests; no label placed; audit minor (a test docstring, fixed). §5 (exporter fields and the cross-module duplicate check in lean/scripts/lean_facts.lean) is not done: recorded in T-hub-paper-attr-curation's evidence as its first deliverable, before any placement. lean/docs regenerated output restored (the certificate would record a DIRTY tree while other loops have uncommitted work).
- A first hub gate was red on papers/dyniso: its ledger is rooted in lean/ too, and I had rebuilt only gfnbounds; dyniso rebuilt (b65ca18b), gate then no new red. Lesson: a lean/ commit moves both gfnbounds and dyniso ledgers.
- gates: lean ✓, roadmap ✓, atlas ✓, hub: no new red
- commits: 90bc76f6 2c15a563 b65ca18b (+ statuses)
- wall time: 03:36–06:20; agents: 1 closer, 1 auditor
- next: T-bz-chapter3 (transcription) if dispatchable; otherwise idle on rulings

## 2026-11-28 07:10 · wave of 1 · T-bz-chapter3 (master)
- T-bz-chapter3 (DEC-195): Benzécri's Chapter 3 (« Compléments sur les convexes », pp. 259–283) transcribed by an agent from the page images (OCR agreement 95.3%), snapshotted, labelled (90 bz-labels) and ledgered by the master: 156 statements (90 new: 23 def, 44 prop, 5 thm, 1 lemma, 9 cor, 8 rem; 46 proved in print, 14 open, 7 informal). TO BE CHECKED BY THE AUTHOR; 37 [sic] and 4 [sic?]; readings and editorial choices OQ-160 (new; OQ-159 had just been taken by /ett-programme).
- A first hub gate was red on papers/benzecri: the ledger records the snapshot's commit, so it is rebuilt after the snapshot commit (fdb2f0ef), as after a Lean commit; then no new red.
- gates: legacy_check ✓, roadmap ✓, atlas ✓, hub: no new red
- commits: 8144a277 fdb2f0ef (+ statuses)
- wall time: 03:57–07:10; agents: 1 transcriber
- next: plan (Chapter 3's rows are new targets for lean-benzecri; result C also needs Ch. 4)

## 2026-11-28 07:40 · plan · roadmap-planner (rule 2)
- Chapter 3 cut into 27 lean-benzecri closer targets covering its 90 rows exactly once (5 ready: T-bz-c3-facettes, -sommes, -dualite, -cone-appui, -propriete-i; 22 planned, by section along the DAG), each with verbatim quotes, the Ch. 1–2 Lean it builds on and an instance of every new definition's hypotheses; Bourbaki results from mathlib (Hahn–Banach, ProperCone duality, Krein–Milman). § 3 Prop. 8 proceeds under the stronger reading of OQ-160 (a), disclosed. Result C needs Chapters 4 and 5: T-bz-chapter4, T-bz-chapter5 added (planned, master transcriptions). No new question.
- gates: roadmap ✓ (312 targets), atlas ✓
- next: a lean-benzecri wave of three (T-bz-c3-facettes, -sommes, -dualite)

## 2026-11-28 09:00 · wave of 3 · T-bz-c3-facettes, T-bz-c3-sommes, T-bz-c3-dualite (lean-benzecri)
- T-bz-c3-facettes: Ch. 3 § 1, 7 labels marked; instance [0,1]; audit clean.
- T-bz-c3-sommes: § 2, Déf. 1, Prop. 1, Remarque 3 marked; Remarques 1–2 partial (imprecise in degenerate cases / wording; its not_remarque1_* refutations kept out of the curated decls while /restate holds papers/benzecri — for T-restate-held-curation); audit minor.
- T-bz-c3-dualite: § 3, Props. 3, 5 marked; Props. 1, 2, 4 partial on OQ-160 (Prop. 1 fails for a separating form on ℓ², argued; holds under the dual-pair reading); audits AUDIT-1 major (Prop. 2 marked on the unruled reading), AUDIT-2 clean after one round.
- All three graduated to strict Benzecri/Chapter3/ (sorry-free, strict imports only). 12 of the 17 rows closed, 5 partial.
- Slip: the per-target commits first failed (they named untracked scaffold paths) while the ledger rebuild went through first (4979259f); redone in order (9e3f854c cc7390fc 853a9dfa, then 943a6159).
- gates: lean-benzecri ✓ (0 sorry in 51 strict files), roadmap ✓, atlas ✓, hub: no new red; restate: 0 new
- commits: 9e3f854c cc7390fc 853a9dfa 943a6159 (+ statuses)
- wall time: 04:33–09:00; agents in parallel: 3 closers, 4 auditors
- next: T-bz-c3-cone-appui, T-bz-c3-propriete-i and the planned § 1–3 follow-ups now unblocked

## 2026-11-28 10:20 · wave of 2 · T-bz-c3-cone-appui, T-bz-c3-propriete-i (lean-benzecri)
- T-bz-c3-cone-appui: § 4, Déf. 1, 1″, 2 marked; Déf. 1′ imprecise (closed half-lines: holds iff W ⊄ {a, a′}); audit minor (« imprecise » wording, a misleading not_ name removed).
- T-bz-c3-propriete-i: § 5, Déf. 1, 2, Prop. 5 marked; Prop. 1 imprecise (only exception U = V = {p}, non-disjoint); Prop. 6 refuted in Lean as printed (ℝ³, degenerate witnesses), true under U ∪ V convex; audit minor, « false as printed » upheld.
- Both graduated to strict Benzecri/Chapter3/. Refutations kept out of the curated decls while /restate holds papers/benzecri (T-restate-held-curation). New OQ-162 (readings; OQ-161 had been taken by another loop; DECISIONS.md was held by /ett-programme for a few minutes).
- gates: lean-benzecri ✓ (0 sorry in 53 strict files), roadmap ✓, atlas ✓, hub: no new red; restate: 0 new
- commits: c3f76733 f9c51c00 484d0582 31bc63e7 (+ statuses)
- wall time: 05:01–10:20; agents in parallel: 2 closers, 2 auditors
- next: the planned Chapter 3 follow-ups whose dependencies are now done (planner to promote)

## 2026-11-28 10:50 · plan · roadmap-planner (rule 2)
- Chapter 3 follow-ups re-checked against the five strict modules: five promoted to ready (T-bz-c3-appui, -facettes-sphere (narrowed), -alpha-somme, -fibres, -facette-ouverte), two split (T-bz-c3-appui-sphere, T-bz-c3-reunion-convexes-sphere, planned), seven planned targets' evidence tightened (dualite-sn/-interieur anchor on dotPairing, so they need not wait on OQ-160; hyperplan-separant goes through the U ∪ V convex form, not the printed Prop. 6; propriete-i-appui must not use Prop. 1's printed precise form). Ch. 4–dependent targets unchanged. No new question.
- gates: roadmap ✓ (314 targets), atlas ✓
- next: T-bz-c3-appui, -facettes-sphere, -fibres (lean-benzecri)

## 2026-11-28 11:40 · wave of 3 · T-bz-c3-appui, T-bz-c3-facettes-sphere, T-bz-c3-alpha-somme (lean-benzecri)
- T-bz-c3-appui: § 1 Déf. 3, Props. 5–6, Remark 2 — all marked; no finding; audit minor (a not_ helper renamed diag_not_isVarieteAppui so /restate does not read it as a refutation).
- T-bz-c3-facettes-sphere: § 1 Déf. 4, 5 — marked, plus the p. 262 transfers; audit minor (forced readings named in SCOPE).
- T-bz-c3-alpha-somme: § 2 Prop. 2 — marked; audit minor.
- All three graduated to strict Benzecri/Chapter3/. Chapter 3: 24 of its 90 rows now closed, 5 partial (benzecri: 99 curated rows).
- gates: lean-benzecri ✓ (0 sorry in 56 strict files), roadmap ✓, atlas ✓, hub: no new red; restate: 0 new
- commits: ebf9a6e7 b12118ad 78ba3fab 951baafa (+ statuses)
- wall time: 05:34–11:40; agents in parallel: 3 closers, 3 auditors
- next: T-bz-c3-fibres, T-bz-c3-facette-ouverte, and the planned follow-ups these unblock

## 2026-11-28 12:40 · wave of 2 · T-bz-c3-facette-ouverte, T-bz-c3-fibres (lean-benzecri)
- T-bz-c3-facette-ouverte: § 1 Prop. 1 marked; the finest locally convex topology built (FinestLocallyConvex.lean, reusable by § 5 Prop. 7); proof-gap finding (the printed reduction needs the facette convex); audit clean.
- T-bz-c3-fibres: § 2 Déf. 2–4, Remark 4, Prop. 3 — all marked; Déf. 4 as printed admits non-supplementary pairs: OQ-163 (new) asks which reading is of record before T-bz-c3-conjugues / -boole-affine use it; audit minor.
- All three modules graduated to strict Benzecri/Chapter3/. Chapter 3: 30 rows closed, 5 partial (benzecri: 105 curated rows).
- gates: lean-benzecri ✓ (0 sorry in 59 strict files), roadmap ✓, atlas ✓, hub: no new red; restate: 0 new
- commits: 295eb936 3e956ac0 63b3028d (+ statuses)
- wall time: 05:59–12:40; agents in parallel: 2 closers, 2 auditors
- next: plan (promote the Chapter 3 follow-ups unblocked by this wave)

## 2026-11-28 13:05 · plan · roadmap-planner (rule 2)
- Six Chapter 3 targets promoted to ready, re-checked against the 11 strict modules: T-bz-c3-dualite-sn, -cone-appui-alpha, -propriete-i-appui, -hyperplan-separant, -appui-sphere, -conjugues (stated under the supplementary pair, OQ-163 (b), with the printed form proved or refuted beside it, so OQ-163 moves marks, not Lean). T-bz-c3-boole-affine refined (waits on -conjugues, not on OQ-163; « comme sup le produit » read as the sum). T-bz-c3-sature, -points-extremaux next to promote. No new question.
- gates: roadmap ✓ (314 targets), atlas ✓
- next: T-bz-c3-dualite-sn, -cone-appui-alpha, -propriete-i-appui (lean-benzecri)

## 2026-11-28 14:10 · wave of 3 · T-bz-c3-dualite-sn, T-bz-c3-cone-appui-alpha, T-bz-c3-propriete-i-appui (lean-benzecri)
- T-bz-c3-dualite-sn: § 3 Props. 6–8 marked (Prop. 8 in both OQ-160 (a) forms); the transposition Remark partial (« la transposition » must be ᵗg⁻¹); audit clean.
- T-bz-c3-cone-appui-alpha: § 4 Prop. 2, Déf. 3, Prop. 3 marked; Prop. 1 partial — true only with open half-lines while Déf. 1′ needs closed ones (no single convention makes both true); audits AUDIT-1 major (Prop. 1 had been marked), AUDIT-2 minor.
- T-bz-c3-propriete-i-appui: § 5 Props. 2–4 marked; audit clean.
- All three graduated to strict Benzecri/Chapter3/. New OQ-164 (the § 4 half-line convention, extending OQ-162 (a); Prop. 3's a ∈ W; the Remark's transposition). benzecri: 116 curated rows.
- gates: lean-benzecri ✓ (0 sorry in 62 strict files), roadmap ✓, atlas ✓, hub: no new red; restate: 0 new
- commits: 47951cd8 7c6a488c 204a72dc 6cfd03e8 (+ statuses)
- wall time: 06:29–14:10; agents in parallel: 3 closers, 4 auditors
- next: T-bz-c3-hyperplan-separant, -appui-sphere, -conjugues (ready)

## 2026-11-28 15:30 · wave of 3 · T-bz-c3-appui-sphere, T-bz-c3-conjugues, T-bz-c3-hyperplan-separant (lean-benzecri)
- T-bz-c3-appui-sphere: § 1 Déf. 6 marked, with the transfers of Props. 5–6 to S(E); audit clean.
- T-bz-c3-conjugues: § 2 Theorem 1 marked under all three readings of OQ-163 (so the ruling moves no mark on it); Lemma and Corollary partial (their P_L « parallèlement à L′ » presupposes L ⊕ L′ = E); audit minor.
- T-bz-c3-hyperplan-separant: § 5 Prop. 7 marked (existence and uniqueness, Mathlib's Hahn–Banach, never the printed Prop. 6); audit minor.
- All three graduated to strict Benzecri/Chapter3/. benzecri: 121 curated rows.
- gates: lean-benzecri ✓ (0 sorry in 65 strict files), roadmap ✓, atlas ✓, hub: no new red; restate: 0 new
- commits: 0df97adf 9242348d 5258b1b2 7f94143a (+ statuses)
- wall time: 06:51–15:30; agents in parallel: 3 closers, 3 auditors
- next: plan (promote T-bz-c3-sature, -points-extremaux, -boole-affine and the rest unblocked)

## 2026-11-28 15:50 · plan · roadmap-planner (rule 2)
- Six Chapter 3 targets promoted to ready (T-bz-c3-boole-affine, -facette-duale, -proprietes-i-ii, -sature, -points-extremaux, -dualite-interieur), re-checked against the 17 strict modules; -reunion-convexes-sphere's dependency on -dualite-interieur dropped (its Corollary is Chapter 2's exists_forall_pos). Chapter 3: 43 of 90 rows closed; 35 without Lean (33 in Chapter 3 targets, 2 also needing Chapter 4); 12 partial waiting only on rulings (OQ-160, -162, -163, -164). No new question.
- gates: roadmap ✓ (314 targets), atlas ✓
- next: three of the six ready (lean-benzecri)

## 2026-11-28 16:50 · wave of 3 · T-bz-c3-boole-affine, T-bz-c3-facette-duale, T-bz-c3-proprietes-i-ii (lean-benzecri)
- T-bz-c3-facette-duale: § 4 Props. 4, 5, 7 and Déf. 4 marked (no half-line convention enters); Prop. 6 partial (needs the facette ∅ of dimension −1); audit minor.
- T-bz-c3-boole-affine: § 2 Theorem 2 (the Boolean algebra) and its Corollary proved, both partial — Theorem 2's « le conjugué » is not unique under OQ-163 (a), the Corollary's lower bound fails at n = 0; audits AUDIT-1 major (Theorem 2 had been marked on a reading), AUDIT-2 minor.
- T-bz-c3-proprietes-i-ii: § 5 Cor. 1 marked; Prop. 8 and Cor. 2 partial (fail only in E = 0); audit minor.
- All three graduated to strict Benzecri/Chapter3/. New OQ-165 (four readings). benzecri: 131 curated rows.
- gates: lean-benzecri ✓ (0 sorry in 68 strict files), roadmap ✓, atlas ✓, hub: no new red; restate: 0 new
- commits: fedb3a41 2b42667c 50c0409a d62c4943 (+ statuses)
- wall time: 07:24–16:50; agents in parallel: 3 closers, 4 auditors
- next: T-bz-c3-sature, -points-extremaux, -dualite-interieur (ready)

## 2026-11-28 18:00 · wave of 3 · T-bz-c3-dualite-interieur, T-bz-c3-sature, T-bz-c3-points-extremaux (lean-benzecri)
- T-bz-c3-dualite-interieur: § 3 Props. 9–10 and the Corollary — all marked; Prop. 10's printed interior/intersection swap replaced by the tube lemma; audit clean.
- T-bz-c3-sature: § 6 Déf., Prop. 1, Corollary — all marked (the greatest prolongation is the union of all; « sauf si » proved as an equivalence); audit clean.
- T-bz-c3-points-extremaux: § 6 Prop. 4 marked (Mathlib's Krein–Milman; the second extreme point from connectedness); audit minor (a not_ helper renamed).
- All three graduated to strict Benzecri/Chapter3/. benzecri: 138 curated rows.
- gates: lean-benzecri ✓ (0 sorry in 71 strict files), roadmap ✓, atlas ✓, hub: no new red; restate: 0 new
- commits: ce41eb4d 0276a3bd 5d279fc1 d7642a74 (+ statuses)
- wall time: 07:48–18:00; agents in parallel: 3 closers, 3 auditors
- next: plan (promote -reunion-convexes, -raccordement, -boole-projectif, -facette-exposee …)

## 2026-11-28 18:20 · plan · roadmap-planner (rule 2)
- Four Chapter 3 targets promoted to ready (T-bz-c3-reunion-convexes, -raccordement, -boole-projectif, -facette-exposee), re-checked against the strict modules and the closers' findings (Theorem 1 of § 5 under E ≠ 0 or V ≠ W; Theorem 3's projective conjugate may be supplementary by definition, so possibly free of OQ-163). Chapter 3 tally: 55 closed, 17 partial (rulings only), 18 without Lean (8 in the ready four, 8 in planned targets, 2 needing Chapter 4). No new question.
- gates: roadmap ✓ (314 targets), atlas ✓
- next: three of the four ready (lean-benzecri)

## 2026-11-28 09:50 · wave of 3 · T-bz-c3-reunion-convexes, T-bz-c3-facette-exposee, T-bz-c3-boole-projectif
- T-bz-c3-reunion-convexes: § 5 Th. 1 (affine) proved (I ⇔ II ⇔ III for E ≠ 0, and for V ≠ W; I ⇔ III in every dimension), unmarked on OQ-166 (« demi-espace H de L » must admit H = L; E = 0); audit minor (round 1 fixed)
- T-bz-c3-facette-exposee: § 4 Prop. 8 closed and marked (both readings of OQ-165 (c)); Prop. 9 proved for W closed, refuted for a non-closed W in K(S(n)), unmarked on OQ-167; audit minor (round 1 fixed)
- T-bz-c3-boole-projectif: § 2 Déf. 5 closed and marked; Déf. 6 (uniqueness of the conjugate), Th. 3 and its Corollary refuted in the printed domain, corrected forms (w open, F(w) line-free, finite dimension) proved, unmarked on OQ-168; audit minor (round 1 fixed)
- four genuine refutations (not_conjugue_unique, not_theoreme3, not_corollaire_algebre_parties, not_prop9_nonclosed) kept out of the curated decls and worded « refuted »: /restate holds papers/benzecri's registers, so they wait on T-restate-held-curation, as not_remarque1_* do
- 7 labels curated (2 marked, 5 partial); OQ-166, OQ-167, OQ-168; kb 0131–0140
- gates: lean-benzecri ✓ (74 strict files, 0 sorry), roadmap ✓, atlas ✓, hub: no new red
- commits: 44ffa161 fbf057a6 8d317a78 e6a9c1d8
- wall time: 08:21–09:50; agents in parallel: 3
- next: T-bz-c3-raccordement (the last ready), then the planner for -balayable-somme, -facette-conique, -reunion-convexes-sphere

## 2026-11-28 09:30 · plan · roadmap-planner (rule 2)
- ready (lean-benzecri): T-bz-c3-balayable-somme (narrowed to § 2 Prop. 4; under OQ-168's line-free hypothesis, the printed form beside it), T-bz-c3-facette-conique (§ 4 Déf. 5, Prop. 10, Déf. 6), T-bz-c3-reunion-convexes-sphere (§ 5 Th. 1′); T-bz-c3-raccordement unchanged
- new planned: T-bz-c3-balayable-somme-prop5 (Prop. 5 + Cor.), T-bz-c3-somme-facettes-coniques (the Remark)
- T-bz-chapter4 planned → needs-ruling (transcribe Chapter 4 as DEC-195 did Chapter 3?); T-bz-chapter5 waits on it
- no other benzecri label without Lean is targetable: the rest wait on Chapter 4/5 or on rulings
- gates: roadmap ✓
- next: three of the four ready (lean-benzecri)

## 2026-11-28 09:46 · wave of 3 · T-bz-c3-facette-conique, T-bz-c3-reunion-convexes-sphere, T-bz-c3-balayable-somme
- T-bz-c3-facette-conique: § 4 Déf. 5 closed and marked; Prop. 10 proved for support ≠ S(n) (imprecise at the interior facette), Déf. 6 on its printed bracket (the cross-reference to § 2's sum holds only for degenerate splittings), both unmarked on OQ-169; audit minor (round 1 fixed)
- T-bz-c3-reunion-convexes-sphere: § 5 Th. 1′ proved in full under the closed hemisphere, every n; false under the open reading; unmarked on OQ-170 (the audit argues closed is forced, so the author can mark without code); audit minor
- T-bz-c3-balayable-somme: § 2 Prop. 4 refuted as printed (the open quarter, OQ-168's defect); corrected form proved in w's coordinates; the Chapter 1 form prop4_produit split into scaffold BalayableSommeProduit.lean on one tagged sorry; unmarked on OQ-171; audit minor (round 1 fixed)
- refutation not_prop4_simplesS_finite kept out of the curated decls, waiting on T-restate-held-curation like the four of the previous wave
- 5 labels curated (1 marked, 4 partial); OQ-169, OQ-170, OQ-171; kb 0141–0150
- gates: lean-benzecri ✓ (77 strict files, 0 sorry; scaffold 1 tagged), roadmap ✓, atlas ✓, hub: no new red
- commits: fe859ba7 7bab2d58 6f6d0590 71977869
- wall time: 09:16–09:50; agents in parallel: 3
- next: T-bz-c3-raccordement alone ready → the planner (T-bz-c3-balayable-somme-prop5 and -somme-facettes-coniques now have their dependencies done)

## 2026-11-28 10:05 · plan · roadmap-planner (rule 2)
- ready: T-bz-c3-prop4-produit (closes the scaffold's tagged sorry; fallback: the isomorphism alone), T-bz-c3-somme-facettes-coniques (the § 4 Remark), T-bz-c3-facette-interieure (the converse behind OQ-169 (a)), with T-bz-c3-raccordement: four lean-benzecri closers
- ready (master): T-hub-paper-attr-export (the @[paper] exporter, lean/), T-bz-c3-dedupe-simplexe and T-btz-seg-unif-dedupe (exclusive, after a wave's closers)
- planned: T-bz-c3-balayable-somme-prop5 (now depends on -prop4-produit), T-bz-c3-balayable-somme-cor (split off)
- T-restate-held-curation widened to the seven benzecri refutations waiting on /restate
- gates: roadmap ✓
- next: three lean-benzecri closers

## 2026-11-28 10:45 · wave of 3 · T-bz-c3-prop4-produit, T-bz-c3-somme-facettes-coniques, T-bz-c3-raccordement
- T-bz-c3-prop4-produit: § 2 Prop. 4's Chapter 1 form (w ≅ PiBase, compatible automorphisms) proved, the scaffold's last tagged sorry closed, statement unchanged; graduated; still unmarked on OQ-168/OQ-171 (t ≠ 1 in general, a gap of the printed proof); audit clean
- T-bz-c3-somme-facettes-coniques: § 4 Remark proved for every p under OQ-172's readings (E = ⊕ Lᵢ; relative interiors; strict bodies); audit minor (round 1 fixed: two linter options removed)
- T-bz-c3-raccordement: § 6 Prop. 3 proved for n ≥ 1 with g₁ = 1, the proof's « Il est clair » formalized; imprecise in S(0); unmarked on OQ-173; audit minor (fixed by the master)
- 3 labels curated (all partial); OQ-172, OQ-173; kb 0151–0162; lean-benzecri's scaffold is empty again
- gates: lean-benzecri ✓ (80 strict files, 0 sorry), roadmap ✓, atlas ✓, hub: no new red
- commits: 8b97dcc4 91d452de b0c00c28 bd650015
- wall time: 09:59–10:45; agents in parallel: 3
- next: T-bz-c3-facette-interieure ready; T-bz-c3-balayable-somme-prop5 unblocked (planner); the exclusive dedupes and T-hub-paper-attr-export (master)

## 2026-11-28 10:55 · plan · roadmap-planner (rule 2)
- ready (lean-benzecri): T-bz-c3-balayable-somme-prop5 (evidence refreshed on the strict prop4_produit), T-bz-c3-simples-somme (the refinement lemma split from -cor), T-bz-c3-boole-projectif-domaines (Th. 3 for open w with a line, and for closed w), T-bz-c3-prop4-tore (t ≠ 1 needed, formalized); with -facette-interieure: five closers
- T-bz-c3-balayable-somme-cor stays planned (depends on -prop5 and -simples-somme)
- lean-gx and lean/: nothing dispatchable without a ruling or an unwritten route
- gates: roadmap ✓
- next: -prop5, -simples-somme, -facette-interieure

## 2026-11-28 11:15 · wave of 3 · T-bz-c3-facette-interieure, T-bz-c3-balayable-somme-prop5, T-bz-c3-simples-somme
- T-bz-c3-facette-interieure: the converse behind OQ-169 (a) proved (supportK F ≠ univ iff F ≠ int W, for any convex body); Prop. 10 holds at every conical facette but int W; still unmarked; audit clean
- T-bz-c3-balayable-somme-prop5: § 2 Prop. 5 proved both ways (⇐ needs Ch. 1 § 3 Prop. 3, uncited by the paper); invariance of homogeneous/sweepable under projective isomorphisms added; unmarked on OQ-168/OQ-171; audit clean
- T-bz-c3-simples-somme: the Corollary's reduction step (simples of a Déf. 5 sum are those of the summands, read in their supports) proved; audit minor (round 1 fixed)
- note: OQ-171's row text still says prop4_produit rests on a sorry; it is proved (8b97dcc4). The register is append-only, so it is recorded here, not edited
- gates: lean-benzecri ✓ (83 strict files, 0 sorry), roadmap ✓, atlas ✓, hub: no new red
- commits: 73afe409 fab78bf0 fd691046 925d77ab
- wall time: 10:45–11:15; agents in parallel: 3
- next: T-bz-c3-balayable-somme-cor (now unblocked; planner), -boole-projectif-domaines, -prop4-tore

## 2026-11-28 11:35 · wave of 2 · T-bz-c3-boole-projectif-domaines, T-bz-c3-prop4-tore
- T-bz-c3-boole-projectif-domaines: § 2 Th. 3 refuted for open w with a line in F(w) (no distributive lattice on the open quarter's distinguished subvarieties), and degenerate for closed w (only ∅ and S(E) distinguished): both corrected hypotheses of theoreme3 are necessary, and the closed alternative of OQ-168 cannot serve Props. 4–5; unmarked; audit clean
- T-bz-c3-prop4-tore: § 2 Prop. 4's torus factor is needed (open segment, every Ψ); OQ-171's clause now formalized; unmarked; audit minor (fixed by the master)
- refutation not_theoreme3_ouvert added to the curation's T-restate-held-curation note (its target's evidence is not edited here)
- gates: lean-benzecri ✓ (85 strict files, 0 sorry), roadmap ✓, atlas ✓, hub: no new red
- commits: 9d95478e fa02fbde ffc51a35
- wall time: 11:08–11:35; agents in parallel: 2
- next: no closer ready → planner (T-bz-c3-balayable-somme-cor is unblocked); master targets T-bz-c3-dedupe-simplexe, T-btz-seg-unif-dedupe, T-hub-paper-attr-export wait

## 2026-11-28 11:45 · plan · roadmap-planner (rule 2)
- T-bz-c3-balayable-somme-cor → ready (evidence refreshed on SimplesSomme, BalayableSommeProp5, BalayableSomme)
- no other closer work without a ruling in benzecri, lean-gx or lean/: after -cor, Chapter 3 is exhausted but for rulings (OQ-160–173), Chapter 4/5 wait on T-bz-chapter4 (needs-ruling)
- then: the master targets T-bz-c3-dedupe-simplexe, T-btz-seg-unif-dedupe (exclusive), T-hub-paper-attr-export; then idle on rulings
- gates: roadmap ✓
- next: T-bz-c3-balayable-somme-cor, with T-btz-seg-unif-dedupe (lean-gx, master) beside it

## 2026-11-28 11:58 · wave of 2 · T-bz-c3-balayable-somme-cor, T-btz-seg-unif-dedupe (master)
- T-bz-c3-balayable-somme-cor: § 2 Corollary of Prop. 5 proved (any finite Déf. 5 sum, every choice of bases; each summand meets Prop. 4's hypotheses, simples and summands correspond); unmarked on OQ-168/OQ-171; audit minor (fixed by the master). Chapter 3 now has Lean for every row but bzprop:c3s3p11 and bzprop:c3s6p2, which need Chapter 4
- T-btz-seg-unif-dedupe (master): E0Surgery.pathLength_le_seg_unif carries the segment bound once; edist_le_seg_unif and E0TraceComplete.pathLength_seg_unif derived from it; E0TraceDev.not_spacelikeDevelopment_graphDev derived from lem_surface_complete_two_lip_hyp_false; nothing renamed or retyped
- gates: lean-benzecri ✓ (86 strict files, 0 sorry), lean-gx ✓, roadmap ✓, atlas ✓, hub: no new red
- commits: 30cf72b9 2275d3a0 9d1ba15b 878cf598
- wall time: 11:35–11:58; agents in parallel: 1 (+ master)
- next: no closer ready; master T-bz-c3-dedupe-simplexe (exclusive, lean-benzecri) and T-hub-paper-attr-export (lean/); then idle on rulings

## 2026-11-28 12:30 · wave of 2 (master) · T-bz-c3-dedupe-simplexe, T-hub-paper-attr-export
- T-bz-c3-dedupe-simplexe: one orthant / simplexS of S(m), in the new Chapter3/Simplexe.lean, re-exported by FacetteDualeInstance; nothing renamed, retyped or re-marked
- T-hub-paper-attr-export: the @[paper] exporter (§5) in lean/scripts/lean_facts.lean; byte-identical with no placement; a fixture fires the three throws (dup label, unwalked placement, glue in an assembly) and fails against the old exporter; audit minor
- open for T-hub-paper-attr-curation (not edited here): wire the fixture into make selftest (tools/selftest.py); regenerate the committed lean/docs/lean-facts.json, stale since Paper/Attribute.lean (36 keys), in its own commit before the first placement; lean_facts counts 5746 declarations for 5739 keys (7 pushed twice), uninvestigated
- gates: lean-benzecri ✓ (87 strict files), lean/ ✓, roadmap ✓, atlas ✓, hub: no new red
- commits: 041dd6e5 921dd4ec b5b7f50b 3acd040b
- wall time: 12:00–12:30
- next: nothing dispatchable in benzecri, lean-gx or lean/ without a ruling

## 2026-11-28 12:50 · wave of 3 · T-alexandrov-ledger (master), T-arch-import-gate (master), T-atlas-overlay-refresh (builder)
- T-alexandrov-ledger: papers/alexandrov ledgered from the ATGV2 revision (DEC-209): 64 labels added, 127 statements, placeholder Lean root (dyniso's precedent) until T-alexandrov-package; curation stub, STORY skeleton; papers-check green
- T-arch-import-gate: tools/import_gate.py in report mode (`make imports`, exit 0; not in `check` before the migration window), tiers in tools/import_tiers.toml, fixture of 14 breakages in selftest; 337 findings today; the tier assignment and rule readings are OQ-174
- T-atlas-overlay-refresh (standing, stays ready): lean-benzecri 041dd6e5 (benzecri edges 279 → 561), lean-gx 30cf72b9 and lean/ b5b7f50b unchanged in edges; 0 page errors; make -B reproducible
- gates: papers-check ✓, selftest ✓, roadmap ✓, atlas ✓, hub: no new red
- commits: c59947e4 3d3126ab
- next: nothing dispatchable in this loop's packages without a ruling; T-alexandrov-package needs its set-up (master), check its status

## 2026-11-28 13:10 · wave of 2 (master) · T-bbs-hs-graduate, T-arch-multiroot-ledgers
- T-bbs-hs-graduate: 33 generic G̃ declarations hoisted verbatim from Interaction.FunnelGTilde into the strict GX.BBS.GTilde; GTilde, PSL2NormalForms and HSSingularities graduated to GX/BBS; nothing restated. The first hub gate went red on papers/bbs (its curation named the scaffold paths); repointed in 2e0609fa, gate re-run green
- T-arch-multiroot-ledgers: [[lean.extra]] roots in ledger.toml (primary [lean] unchanged), read by ledger.py (per-root strict/scaffold, roots[] with one git_commit each) and doubledag.py (facts merged); all 16 ledgers byte-identical; 7 tests; atlas, restate.py and dag_reconcile.py still read the primary root only (T-arch-multiroot-atlas)
- note: kb/0068 (lean-gx) still says the G̃ toolkit lives in FunnelGTilde; the committed reports/doubledag/gfnbounds output drifts from what the tool now writes (pre-existing)
- gates: lean-gx ✓ (95 strict files), selftest ✓, tests ✓, roadmap ✓, atlas ✓, hub: no new red (after the fix)
- commits: efff5f1c e91fc63d e6ed9b03 2e0609fa
- next: nothing dispatchable without a ruling but the standing builder

## 2026-11-28 13:30 · wave of 2 · T-arch-rename-tool (master), T-atlas-overlay-refresh (builder)
- T-arch-rename-tool: tools/rename_tool.py (plan by default; apply only on a scratch copy; check), fixture of four breakages in selftest, 13 tests; on a scratch copy a toy Causal.Flat → Lorentzian.Flat map shows 13 relative namespace/open sites to fix by hand before the window; the inverse map restores the tree byte for byte. Its check found three dangling headlines in reports/atlas/hub.toml (Causal.geroch_*, GX.e0_cbg), fixed in this commit
- T-atlas-overlay-refresh (standing, stays ready): lean-gx at efff5f1c, edges unchanged (btz 128, gx 970, bbs 42); 0 page errors
- T-arch-package-leases not dispatched: it edits tools/lease.py, live for all three loops, and the /ett-programme and /egf-programme skills, which those loops own; it needs a moment when the other loops are idle (or the author's say)
- gates: selftest ✓, tests ✓, roadmap ✓, atlas ✓, hub: no new red
- commits: cb468af7
- next: T-arch-package-leases when the other loops are idle; otherwise only rulings remain

## 2026-11-28 13:40 · master · T-bbs-informal-triage
- T-bbs-informal-triage: bbsrem:far_know_kind_singular, bbsrem:photon, bbsrem:now_allow_ourselves_qualify bucket T (informal: physics names and a naming convention); bbsrem:positive_negative2 re-pointed at T-bbs-q8 beside its parent; no Lean change
- gates: roadmap ✓, atlas ✓, hub: no new red
- commits: 7989c904 a5e2d19d
- next: only T-arch-package-leases (waits for the other loops to be idle) and rulings remain

## 2026-11-28 13:55 · master · T-yamabe-poincare-binder
- T-yamabe-poincare-binder: MeasuredModel.isFiniteMeasure_of_rellich (Rellich at M.one forces vol g finite); the IsFiniteMeasure binder dropped from meanPoincare_of_rellich, lambda1_pos_of_rellich, def_constants_of_analytic; checklist corrected; no statement of record changed
- gates: lean-yamabe ✓ (32 strict files), roadmap ✓, atlas ✓, hub: no new red
- commits: 49304052 fdad786d
- next: see the wave line; T-arch-package-leases waits for the other loops to be idle

## 2026-11-28 14:05 · idle: waiting on rulings
- T-atlas-overlay-refresh (standing, stays ready): lean-yamabe at 49304052, yamabe and perforated edges rebuilt, make -B reproducible, 0 page errors
- nothing else dispatchable: T-ett-apply-rulings (lean-causal, held by /ett-programme), T-nonacyclic-source (Overleaf credentials, hyperlolipop), T-restate-held-curation (registers held by /restate), T-arch-package-leases (edits tools/lease.py, live for all three loops, and the other loops' skills: needs them idle, or the author's say)
- needs-ruling: T-bz-transcription-check, T-bz-chapter4, T-bbs-q8, T-perf-dilute-limit, T-perf-scope, T-btz-scope, T-alexandrov-package, T-hub-paper-attr-rollout, T-gfn-appendix-scope, T-btz-headline-repr, T-bbs-w4-externals, T-btz-cauchy-regularity
- open questions for the author added today: OQ-166 to OQ-174 (Benzécri Chapter 3 readings; the import-tier reading)
- the loop stops here until a DEC row rules one of these

## 2026-11-29 01:00 · rulings under the widened delegation (BBS focus) · T-bbs-hcausal-apex-degree dispatched
- the author widened DEC-213 (2026-11-28, recorded in the skill: BBS first; definitional choices free; Benzécri transposable)
- BBS: T-bbs-hcausal-apex-degree unblocked (OQ-139 ruled by DEC-231) and dispatched; T-bbs-q8 and T-bbs-w4-externals closed (already ruled by DEC-214, DEC-215); the 36 bbs rows naming T-bbs-q8 re-pointed at T-bbs-layer-home, now ready (f5b63871)
- Benzécri Ch. 3: OQ-162 to OQ-173 ruled as DEC-236 to DEC-247 (delegated; reversible by the author); 17 rows marked in the strict Lean's docstrings (d61d8dea, ledger d6683529); about ten more wait only on T-restate-held-curation
- left to the author: OQ-160 (transcription), OQ-174 beyond DEC-235, T-bz-transcription-check, T-bz-chapter4 (priority outside BBS); OQ-150–159, 161 (btz, ETT side) not taken this iteration
- gates: lean-benzecri ✓, roadmap ✓, registers ✓; hub: NEW RED papers-check restate on papers/bbs (3 restatement entries blocked on OQ-116, OQ-120, OQ-131, which DEC-213's batch ruled) and gate-tests through it — in /restate's leased register, not this loop's; for /restate to move them
- next: T-bbs-hcausal-apex-degree integration; T-bbs-layer-home (the κ-family suspension) in the next wave

## 2026-11-29 01:40 · wave of 1 · T-bbs-hcausal-apex-degree
- T-bbs-hcausal-apex-degree: degree_eq_of_isApexLink (new scaffold HSApexDegree) closes HSCausal's last tagged sorry; isCausalLine_iff sorry-free both ways; bbsdef:Hcausal marked under DEC-231 (scaffold, sorry-free; it graduates with BBS's HS chain); audit minor; the surface-wide refutation held for /restate
- gates: lean-gx ✓ (scaffold 4 sorrys), roadmap ✓; hub: the same red as at 01:00 only (papers/bbs restate, /restate's register, 3 entries blocked on OQs DEC-213's batch ruled)
- commits: 94699066 24443167
- next: T-bbs-layer-home (the κ-family suspension, DEC-214); a planning run to re-curate the bbs rows still partial on OQs that DEC-214 to DEC-235 ruled, and to plan graduating BBS's sorry-free HS chain

## 2026-11-29 02:00 · plan · roadmap-planner (rule 2, BBS focus)
- T-bbs-layer-home → umbrella (planned) over seven parts: T-bbs-kappa-model and T-bbs-hs-futpast ready; -kappa-suspension, -singular-ads-spacetime, -singular-lines, -futpast, -ctc planned; T-bbs-ads-models and T-bbs-s6-causal carry the rest
- T-bbs-recurate-ruled (master, after the graduation): 19 bbs rows whose OQs DEC-214–235 ruled; new closers T-bbs-ipm-rulings, T-bbs-susp-independence (ready), -bisusp-quotient, -p-p-so12, -link-determines, -holonomy-bridge, -positive-every (planned); T-3p1-theorem-m-theta-zero ready
- T-bbs-hs-chain-graduate (master, exclusive, lean-gx) ready: the sorry-free HS chain to strict GX/BBS, in import order
- finding: under DEC-232 the library's space-like/light-like positivity is the paper's negativity; T-bbs-holonomy-bridge gates four marks
- new author question: T-3p1-theta-graduate (graduate the 3+1 research module TheoremMTheta as BBS.Local?) — the author's standing reservation on the 3+1 modules
- next: T-bbs-hs-chain-graduate alone in lean-gx (exclusive), then a wave of the lean-gx BBS closers

## 2026-11-29 02:15 · master · T-bbs-hs-chain-graduate
- T-bbs-hs-chain-graduate: the ten sorry-free HS modules of BBS graduated to strict GX/BBS (lean-gx 105 strict files); HSPositiveMass's vestigial FunnelGTilde import dropped; bbs curation repointed, stale scaffold overrides dropped; bbsdef:Hcausal reads closed
- gates: lean-gx ✓, roadmap ✓; hub: only the known red (papers/bbs restate register, /restate's)
- commits: ba2c15c1 (+ ledgers)
- next: lean-gx BBS closers (T-bbs-kappa-model, T-bbs-hs-futpast, T-bbs-ipm-rulings) and T-bbs-recurate-ruled (master)

## 2026-11-29 03:10 · wave of 3 · T-bbs-kappa-model, T-bbs-hs-futpast, T-bbs-ipm-rulings
- T-bbs-kappa-model: the κ-family X_κ, G_κ (DEC-214), every κ and dimension; stabiliser SO₀(1,d), HS^d the link; rays and E_κ(p₀) = {x₀ > −1} at κ = −1; l.631–632 imprecise (the conjugate point excluded); audit minor (fixed)
- T-bbs-hs-futpast: the causal clauses of bbsprop:classising at the HS level (component counts by type); l.538–539 refuted as a characterization (Misner); unmarked, the AdS half waits on the umbrella's parts; audit minor (fixed)
- T-bbs-ipm-rulings: the arcs in their ruled forms; bbsdef:lies_denote_respectively_set, lies_domain_respectively_set, circle_developing_map_preimages marked under DEC-218 and the new delegated DEC-248 (i±_c at light-like p as a closure; « open domain » an open set); audit minor (fixed)
- all three graduated to strict GX/BBS (lean-gx 108 strict files)
- gates: lean-gx ✓, roadmap ✓, registers ✓; hub: only the known red (papers/bbs restate register, /restate's)
- commits: 23c859a3 f7c04e95 11dd1a80 42ed368f
- next: T-bbs-susp-independence, T-3p1-theorem-m-theta-zero, T-bbs-recurate-ruled (master); T-bbs-kappa-suspension now has its base

## 2026-11-29 03:40 · wave of 2 · T-bbs-susp-independence, T-3p1-theorem-m-theta-zero
- T-bbs-susp-independence: 𝔢(L) independent of the developing data up to an HS-isomorphism fixing the apices (DEC-225 (c)); graduated to GX/BBS; audit clean
- T-3p1-theorem-m-theta-zero: the remark for every regular annulus and every Θ, no ι′_L; delegated DEC-249 makes it the form of record and the ι′_L clause immaterial; stays in the scaffold (imports the reserved 3+1 TheoremMTheta); audit minor (no Θ = 0 annulus instance: needs an HS-surface quotient)
- gates: lean-gx ✓ (109 strict files), roadmap ✓, registers ✓; hub: only the known red (papers/bbs restate register, /restate's)
- commits: 01d8c9c1 fd1b2007 e032d2e3
- next: T-bbs-recurate-ruled (master); T-bbs-kappa-suspension and the other umbrella parts (planner)

## 2026-11-29 04:10 · master · T-bbs-recurate-ruled
- the 19 bbs rows whose OQs DEC-214–249 ruled: 9 marked (5 newly: hs_surface_topological_surface_endowed, case_tachyons_see_remark, has_positive_mass_simple, masspositive, however_no_positive_negative), 10 partial with their targets named (T-bbs-holonomy-bridge gates four positivity rows); refutations kept out of the decls for /restate; the stale IPm mark on the printed lies_domain removed
- gates: lean-gx ✓, roadmap ✓; hub: only the known red (papers/bbs restate register, /restate's)
- next: planner — T-bbs-holonomy-bridge, T-bbs-kappa-suspension, T-bbs-p-p-so12, T-bbs-bisusp-quotient

## 2026-11-29 04:30 · plan · roadmap-planner (rule 2, BBS focus)
- ready (lean-gx): T-bbs-holonomy-bridge (the DEC-232 bridge, gates four marks), T-bbs-kappa-suspension (narrowed to the regular part e*(Σ), one gluing construction for every κ), T-bbs-p-p-so12
- new: T-bbs-kappa-suspension-vertex (the vertex for compact Σ; the « only if » of « a manifold only when Σ ≅ S² » a named cited input)
- T-bbs-bisusp-quotient, -singular-ads-spacetime, -singular-lines wait on the suspension pieces
- next: the three ready closers

## 2026-11-29 05:20 · wave of 3 · T-bbs-holonomy-bridge, T-bbs-kappa-suspension, T-bbs-p-p-so12
- T-bbs-holonomy-bridge: IsPositiveGlue, the paper's positivity (DEC-232); hs_surface_interaction_singular_line, cheminsing, previous_section_observed_only marked; cuttachyon2's printed past clause refuted (for /restate), partial; audit minor (fixed)
- T-bbs-kappa-suspension: the general gluing GXGlue (germ-wise, maximal atlas) and e*(Σ); e*(HS^d) ≅ E_κ(p₀) ∖ p₀; audit minor (two finding wordings: Hausdorffness is asserted at l.654–655, not used; the printed relation needs single-element chart changes, available for paracompact Σ — recorded in DEC-250 (c))
- T-bbs-p-p-so12: bbsrem:p_p in SO(1,2) for every space-like circle, marked under DEC-228 (a); audit clean
- delegated DEC-250: the link reading of surgery singularities, IsPositiveGlue of record, the germ-wise gluing
- all three graduated (lean-gx 112 strict files)
- gates: lean-gx ✓, roadmap ✓, registers ✓; hub: only the known red (papers/bbs restate register, /restate's)
- commits: 97d074a6 01be045c 6b4404d7 f1a52323
- next: T-bbs-kappa-suspension-vertex, T-bbs-bisusp-quotient (both now unblocked; planner)
- 05:35 correction: 444859d7 was pushed before the gate verdict was read; it carried a new red (bbs ledger check: two rows named HSCheminsing declarations without listing the file; prose inside three bbsrem:p_p decls). Fixed in the next commit; the gate re-run shows only the known restate red

## 2026-11-29 06:40 · wave of 3 · T-bbs-kappa-suspension-vertex, T-bbs-bisusp-quotient, T-bbs-link-determines
- T-bbs-kappa-suspension-vertex: e(Σ) = e*(Σ) ∪ {p̄}; e*(Σ) ≅ Σ × ℝ; for compact Σ (bounded atlas) e(Σ) is the cone, Hausdorff, atlas-independent; audit minor (fixed)
- T-bbs-bisusp-quotient: BiSusp L is the paper's quotient over an atlas of record; bbsdef:singular_hs_surface_oriented_surface marked under DEC-225 and DEC-251; audit minor (fixed)
- T-bbs-link-determines: links determine singular points (every type); the converse refuted for Misner links by chirality (structure half whatever the group, germ half under SO₀(1,2)); the converse's general case on one tagged sorry (scaffold); audit minor (fixed)
- delegated DEC-251: the atlases of record (relatively compact restrictions of maximal-atlas charts); the maximal-atlas pathology a scope note; « connected domains » alone left open for surfaces
- lean-gx: 115 strict files, scaffold 5 tagged sorrys (LinkDeterminesOpen new)
- gates: lean-gx ✓, roadmap ✓, registers ✓; hub: only the known red (papers/bbs restate, /restate's), FAIL lines checked before push
- commits: 9582067e cd2bd48a adebb686 1759af74
- next: T-bbs-singular-ads-spacetime (now unblocked), T-bbs-positive-every; planner for the rest of the umbrella

## 2026-11-29 07:50 · wave of 2 · T-bbs-positive-every, T-bbs-singular-ads-spacetime
- T-bbs-positive-every: some-link ↔ every-link positivity, 𝔢(L) positive iff L, cone angle and regularity invariant at an apex; audit minor (an elliptic instance added)
- T-bbs-singular-ads-spacetime: IsSingularKSpacetime (AdS at κ = −1) and the lifted-atlas e(Σ) for singular Σ; delegated DEC-252 fixes its four readings; partial on lift existence (« lifted ⇒ singular HS-surface » only), to be planned as a target; audit minor (fixed)
- lean-gx: 117 strict files
- gates: lean-gx ✓, roadmap ✓, registers ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- next: planner — the lift-existence target, T-bbs-singular-lines (now unblocked), T-3p1-theorem-g refresh

## 2026-11-29 08:10 · plan · roadmap-planner (rule 2, BBS focus)
- ready (lean-gx): T-bbs-singular-lines (narrowed), T-bbs-lift-existence (new; unblocks bbsdef:singular_ads_spacetime_manifold), T-3p1-theorem-g-ends (new: the positivity bridge to FunnelGTilde and the C₋ ends), T-bbs-link-determines-descent (new: step 2 of the converse)
- planned: T-bbs-singular-lines-type, T-bbs-link-determines-converse (the light-like degree-0 case, no route yet); T-3p1-theorem-g rewritten on the current library (waits on G0, wave W4)
- next: singular-lines, lift-existence, theorem-g-ends

## 2026-11-29 09:50 · wave of 3 · T-bbs-lift-existence, T-bbs-singular-lines, T-3p1-theorem-g-ends
- T-bbs-lift-existence: lifts exist for every paracompact singular HS-surface; bbsdef:singular_ads_spacetime_manifold marked under DEC-253 (a); audit minor (fixed)
- T-bbs-singular-lines: the translation R_μ along a line; bbsdef:singline (germ reading, DEC-253 (b)) and bbsrem:singular_ads_manifold_cone (DEC-234 (c)) marked; audit minor (fixed)
- T-3p1-theorem-g-ends: TheoremGData and G's three end rows over (N); elliptic read as DEC-253 (c); scaffold (imports the reserved 3+1 modules); audit minor (fixed)
- delegated DEC-253: paracompact local models, the germ reading of singline, the wide elliptic reading of G
- lean-gx: 119 strict files; scaffold 5 tagged sorrys
- gates: lean-gx ✓, roadmap ✓, registers ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: 80d85709 8fc8851f 5bd7231d (+ ledgers)
- next: T-bbs-link-determines-descent (ready), T-bbs-singular-lines-type (now unblocked), T-bbs-futpast; planner

## 2026-11-29 07:15 · wave of 3 · T-bbs-singular-lines-type, T-bbs-link-determines-descent, T-bbs-futpast
- T-bbs-singular-lines-type: every singular-line point has a type, the antipodal class {t, t⁻} of record (delegated DEC-254); uniqueness along a line one tagged sorry (scaffold SingularLinesTypeOpen); bbsdef:singline's type clause partial; audit minor (fixed)
- T-bbs-link-determines-descent: the descent step of the converse of l.850–853 proved; the apex reading at degree-0 non-de-Sitter apices stays one tagged sorry (T-bbs-link-determines-converse); time-like coverage reworded, not proved; audit minor (fixed)
- T-bbs-futpast: I±(vertex) = e(ℍ±) and every count of l.1043–1059 in the local models at κ = −1; one inclusion in an arbitrary spacetime, the converse needs germ independence; readings delegated DEC-255; bbsprop:classising partial, unmarked; audit minor (fixed)
- lean-gx: 122 strict files; scaffold 6 tagged sorrys in 5 files (the message of 7c185a5a says « 7 over 6 files »: wrong, this is the count)
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: 7c185a5a 1f297a3c 816208e9 059651b3 (ledgers)
- wall time: 06:20–07:15; agents in parallel: 3
- next: no BBS closer target is ready: the planner (rule 2), BBS focus (T-bbs-link-determines-converse, T-bbs-ctc, T-bbs-s6-causal, germ independence at the vertex)

## 2026-11-29 07:35 · plan (rule 2, BBS focus)
- ready (closer, lean-gx): T-bbs-link-determines-timelike, T-bbs-futpast-line-points, T-bbs-ctc-if, T-bbs-s6-achronal, T-bbs-jpm, T-bbs-tachyon-links; readings written as readings to take (DEC-213/250/255), no new author question
- planned: T-bbs-vertex-germ-rigidity (research, no route yet for the winding of lifts), -futpast-converse, -singular-lines-type-unique, -s6-closure-lemma, -s6-stable, -s6-cauchy, -s6-extension, -ads-global, -ads-btz-lines
- reshaped: -link-determines-converse (light-like degree 0 only), -ctc (the « only if »), -s6-causal and -ads-models now umbrellas
- gates: roadmap ✓, atlas ✓ (roadmap-only commit; no Lean)
- next: wave --owner closer,master: T-bbs-link-determines-timelike, T-bbs-futpast-line-points, T-bbs-ctc-if

## 2026-11-29 08:00 · wave of 3 · T-bbs-link-determines-timelike, T-bbs-futpast-line-points, T-bbs-ctc-if
- T-bbs-link-determines-timelike: the converse of l.850–853 at time-like apices and for every pair but light-like apices in opposite pieces; the kind of an apex a germ invariant (DEC-256 (c)); the remaining sorry is « no germ isomorphism between opposite light-like apices » (if false, the converse fails there in the moved-p reading; open); audit minor (fixed)
- T-bbs-futpast-line-points: futures, pasts and every clause of bbsprop:classising at every point of a singular line, as germs (DEC-256 (a)); label partial; audit clean
- T-bbs-ctc-if: the « if » half of bbslem:CTC for every κ, Misner CTCs at the vertex (DEC-256 (b)); label partial; audit minor (fixed)
- delegated DEC-256; lean-gx: 125 strict files, scaffold 6 tagged sorrys in 5 files
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: d57923bb e8f65690 e9f2cb05 17b0666d (ledgers)
- wall time: 07:29–08:00; agents in parallel: 3
- next: T-bbs-s6-achronal, T-bbs-jpm, T-bbs-tachyon-links

## 2026-11-29 08:35 · wave of 3 · T-bbs-s6-achronal, T-bbs-jpm, T-bbs-tachyon-links
- T-bbs-s6-achronal: closed 3/3 labels (bbsdef:subset_achronal_resp_acausal, bbsdef:locally_achronal_subset_edgeless, bbsdef:space_like_surface_closed_edgeless), marked under DEC-257 with structure-level instances on GX.flatStructure; audits AUDIT-1 minor (instances asked), AUDIT-2 minor (wording; fixed at graduation)
- T-bbs-jpm: J± of the vertex = {x} ∪ e(causPart) (DEC-258 (c)); research, no label; audit clean
- T-bbs-tachyon-links: closed 3/3 labels (bbsrem:positive_negative, bbsrem:positive_negative2, bbsrem:degk), marked under DEC-250 (a)/(b), DEC-258 (a)/(b), DEC-227; audit minor (fixed)
- delegated DEC-257, DEC-258; lean-gx: 128 strict files, scaffold 6 tagged sorrys in 5 files; bbs ledger 27 Lean-stated (was 22)
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: d53cd9a4 fea12f98 6d66c1bb f900ebea (ledgers)
- wall time: 07:59–08:35; agents in parallel: 3
- next: no BBS closer ready: the planner (rule 2), BBS focus (germ rigidity at the vertex, § 6 closure lemma and stable causality, -ctc « only if », global AdS)

## 2026-11-29 08:55 · plan (rule 2, BBS focus)
- ready (closer, lean-gx): T-bbs-vertex-germ-rigidity (route for time-like, space-like and trivial holonomy), T-bbs-ctc (the « only if », curves off the singular set), T-bbs-s6-precausality (FutPast's curves as an ETT Precausality/Causality), T-bbs-ctc-misner-line, T-bbs-ads-global (ũAdS₃)
- readings settled as delegated DEC-259: the curves the CTC « only if » counts, § 6's particle predicates, § 6.3's Lorentzian metric as an ETT Causality (stabletime a named cited input), the construction of ũAdS₃
- planned: T-bbs-ctc-singular, T-bbs-vertex-germ-rigidity-lightlike (planner), T-bbs-ads-geodesics; s6-closure-lemma, -stable, -cauchy now on s6-precausality
- gates: roadmap ✓, registers ✓, atlas ✓ (no Lean)
- next: T-bbs-vertex-germ-rigidity, T-bbs-ctc, T-bbs-s6-precausality
- correction (09:05): DEC-259 was pushed in 24a801c8 with a malformed row (a bare |y| split it into 9 cells), registers check red; repaired in the next commit (delimiters only, the ruling unchanged), registers ✓

## 2026-11-29 09:50 · wave of 3 · T-bbs-vertex-germ-rigidity, T-bbs-ctc, T-bbs-s6-precausality
- T-bbs-vertex-germ-rigidity: a vertex germ isomorphism is one h ∈ G_κ (every type, m = ±1), rigid for semisimple target holonomy (DEC-261): h = diag(1, B), B p = ±p′; partial (descent to the links, parabolic lines open); audit minor (fixed)
- T-bbs-ctc: the « only if » half of bbslem:CTC off the singular set, every κ (DEC-259 (a)); bbslem:CTC now an equivalence in the regular part, still partial; findings l.1080–1081 (sin², not cos²) and the light-like boundary gap; audits AUDIT-1 major (a false κ > 0 remark, a stray bold mark; the Lean right), AUDIT-2 clean
- T-bbs-s6-precausality: an ETT Precausality on every singular κ-structure (DEC-260), a Causality for regular κ ≤ 0; four tagged sorrys in scaffold SingularCausalityOpen; audit minor (fixed)
- integration: two name clashes caught by the strict root build (clamp01 with Achronal, kForm_smul with SingularCausality), renamed in CTCOnlyIf
- delegated DEC-260, DEC-261; lean-gx: 131 strict files, scaffold 10 tagged sorrys in 6 files
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: 00602fcf 97b2c86c 56e1dd82 be40a3b6 (ledgers)
- wall time: 08:49–09:50; agents in parallel: 3
- next: T-bbs-ctc-misner-line, T-bbs-ads-global (two BBS closers ready); planner after

## 2026-11-29 10:20 · wave of 2 · T-bbs-ctc-misner-line, T-bbs-ads-global
- T-bbs-ctc-misner-line: CTCs near every Misner point of any singular κ-spacetime, every κ; « no future, no past » in the model and through the Misner model (DEC-262 (d)), for M's curves of record one tagged sorry (scaffold CTCMisnerLineOpen); bbsprop:classising partial; audit minor (fixed)
- T-bbs-ads-global: ũAdS in every dimension (DEC-259 (d)): covering, deck ℤ, charts 𝒜_n ordered by causal curves, conjugate points at p̃₀; research, no label; audit minor (fixed)
- delegated DEC-262; lean-gx: 133 strict files, scaffold 11 tagged sorrys in 7 files; no name clash (scanned before the build)
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: bcd2d944 1be1f9d9 1185b7d1 (ledgers)
- wall time: 09:43–10:20; agents in parallel: 2
- next: no BBS closer ready: the planner (rule 2), BBS focus (futpast-converse now on germ rigidity, s6-closure-lemma/-stable/-cauchy on s6-precausality, ads-geodesics, ctc-singular, vertex-germ-rigidity-lightlike)

## 2026-11-29 10:35 · plan (rule 2, BBS focus)
- ready (closer, lean-gx): T-bbs-ads-loc-trans (KLe/KLt locally transitive for κ < 0), T-bbs-futpast-converse-semisimple (germ independence off light-like lines; closes CTCMisnerLineOpen), T-bbs-linktype-moved, T-bbs-ads-geodesics
- planned: T-bbs-singular-lines-type-semisimple, T-bbs-s6-timelike-causality, T-bbs-s6-cauchy-defs; futpast-converse and singular-lines-type-unique narrowed to light-like lines; the light-like rigidity reduced to one boundedness statement (in its evidence; NOTES entry not yet written)
- readings settled as delegated DEC-263: germ independence of record; AdS geodesics as plane sections of the quadric
- gates: roadmap ✓, registers ✓, atlas ✓ (no Lean)
- next: T-bbs-ads-loc-trans, T-bbs-futpast-converse-semisimple, T-bbs-linktype-moved

## 2026-11-29 11:05 · wave of 3 · T-bbs-futpast-converse-semisimple, T-bbs-ads-loc-trans, T-bbs-linktype-moved
- T-bbs-futpast-converse-semisimple: germ independence off parabolic light-like lines (DEC-263 (a) amended by DEC-264); at κ = −1 the converse of the local futures and Misner « no future, no past » for M's curves of record; scaffold CTCMisnerLineOpen closed and removed; bbsprop:classising partial; audit minor (fixed)
- T-bbs-ads-loc-trans: KLe/KLt transitive near the diagonal for every κ < 0; two of SingularCausalityOpen's four sorrys closed; audit minor (fixed at graduation)
- T-bbs-linktype-moved: a moved isomorphism preserves the link type (13 cases); audit minor (fixed)
- delegated DEC-264; lean-gx: 136 strict files, scaffold 8 tagged sorrys in 6 files (was 11 in 7)
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: 120ae7c5 8b5654af c7dd5f54 01faa386 (ledgers)
- wall time: 10:29–11:05; agents in parallel: 3
- next: T-bbs-ads-geodesics alone is ready: the planner first (rule 2), BBS focus (s6-timelike-causality, singular-lines-type-semisimple now unblocked; s6-cauchy-defs)

## 2026-11-29 11:20 · plan (rule 2, BBS focus)
- ready (closer, lean-gx): T-bbs-s6-timelike-causality, T-bbs-singular-lines-type-semisimple, T-bbs-vertex-germ-rigidity-all (new), with T-bbs-ads-geodesics
- research: papers/bbs/NOTES-3+1.md N12, germ rigidity at the vertex for non-trivial holonomy, light-like included ([r]: s′ constant on radial half-planes, so h p₀ = p₀); T-bbs-vertex-germ-rigidity-lightlike done by it; the HS-level LinkDeterminesOpen question stays open
- reading settled as delegated DEC-265: the strict § 6 time-like Causality at κ = −1; the hypothesis-free rigidity to be ruled when T-bbs-vertex-germ-rigidity-all graduates
- refined: futpast-converse and singular-lines-type-unique now on -vertex-germ-rigidity-all; s6-cauchy-defs, s6-closure-lemma (needs the particle predicates stated), s6-stable (the gluing proves openness itself)
- gates: roadmap ✓, registers ✓, atlas ✓ (no Lean)
- next: T-bbs-singular-lines-type-semisimple, T-bbs-s6-timelike-causality, T-bbs-ads-geodesics

## 2026-11-29 12:05 · wave of 3 · T-bbs-singular-lines-type-semisimple, T-bbs-ads-geodesics, T-bbs-s6-timelike-causality
- T-bbs-singular-lines-type-semisimple: the descent of vertex readings to circles; the type of a singular line (antipodal class) unique and constant at points with a semisimple link (DEC-266 (d)); SingularLinesTypeOpen narrowed to Q(p′) = 0, ρ′ ≠ 1; audit minor (fixed)
- T-bbs-ads-geodesics: geodesics and totally geodesic planes as plane sections, their trichotomies, c₊, lifts to ũAdS (DEC-266 (a)–(c)); finding l.415–419 imprecise as printed; audit minor (fixed)
- T-bbs-s6-timelike-causality: the strict § 6 Causality at κ = −1 (DEC-265); ℍ± open for every p (HSFutPast SCOPE (b) first clause closed); SingularCausalityOpen narrowed to κ ≠ −1; audit minor (fixed)
- delegated DEC-265, DEC-266; lean-gx: 139 strict files, scaffold 8 tagged sorrys in 6 files
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: 6d64b0ee 7430e283 cc18e5bc 12406e5f (ledgers)
- wall time: 11:16–12:05; agents in parallel: 3
- next: T-bbs-vertex-germ-rigidity-all (ready); then the planner (s6-cauchy-defs, s6-closure-lemma with the particle predicates, s6-stable, ads-btz-lines, futpast-converse and singular-lines-type-unique on -rigidity-all)

## 2026-11-29 12:15 · plan (rule 2, BBS focus)
- ready (closer, lean-gx): T-bbs-s6-particle-structure, T-bbs-s6-flat-sheet, T-bbs-s6-stable-defs, with T-bbs-vertex-germ-rigidity-all (priority 8)
- planned: T-bbs-s6-pushoff (time-like curves pushed off the particle lines, l.2442–2444), T-bbs-ctc-vertex-curves (planner research: can a CCC of e(Σ) pass through the vertex without a CCC of Σ); s6-cauchy-defs, s6-closure-lemma, s6-stable, ctc-singular re-pointed; ads-btz-lines not closer-sized (no tachyon data, no Causality on ũAdS, no gluing)
- readings settled as delegated DEC-267: the particle predicates through the vertex reading, the flat comparison on one sheet, M* through curves avoiding the singular set, curves of Σ through singular points by slices
- gates: roadmap ✓, registers ✓, atlas ✓ (no Lean)
- next: T-bbs-vertex-germ-rigidity-all, T-bbs-s6-particle-structure, T-bbs-s6-flat-sheet

## 2026-11-29 12:55 · wave of 3 · T-bbs-vertex-germ-rigidity-all, T-bbs-s6-particle-structure, T-bbs-s6-flat-sheet
- T-bbs-vertex-germ-rigidity-all: germ rigidity at the vertex without hypothesis, parabolic light-like included (NOTES N12 held, more simply); DEC-268 supersedes DEC-261 (b); SingularLinesTypeOpen's last sorry closed, graduated: the type of every singular line is unique and constant; audit minor (fixed)
- T-bbs-s6-particle-structure: the § 6 particle predicates (DEC-267 (a)); « no interaction » a theorem; audit minor (the « massive » reading; fixed)
- T-bbs-s6-flat-sheet: absolute minimality; the flat § 6 Causality is Causal.minkowski 2 on one sheet (DEC-267 (b)); audit minor (fixed)
- delegated DEC-267, DEC-268; lean-gx: 143 strict files, scaffold 7 tagged sorrys in 5 files
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: b54fa986 841633cb 6f3c635d f4b86158 (ledgers)
- wall time: 12:13–12:55; agents in parallel: 3
- next: T-bbs-s6-stable-defs ready; the planner (futpast-converse and its light-like case now on -rigidity-all, s6-cauchy-defs, s6-pushoff, ctc-vertex-curves research)

## 2026-11-29 13:05 · plan (rule 2, BBS focus)
- ready (closer, lean-gx): T-bbs-futpast-converse (the last case, on vertex_germ_rigidity_all), T-bbs-s6-cauchy-defs, T-bbs-link-determines-converse (the HS apex germ: NOTES N13 § 2 corrects N12, the radial method transfers), T-bbs-interaction-clause (ruled by delegated DEC-269 (c)), with T-bbs-s6-stable-defs
- research: papers/bbs/NOTES-3+1.md N13 (§ 1 the FutPastConverse fix, § 2 the HS apex G p = p′, § 3 the vertex of bbslem:CTC reduced, § 3.4 the vertex clause); T-bbs-ctc-vertex-curves's note written, two cases open
- delegated DEC-269: the Cauchy readings, germ independence without hypothesis, the vertex clause of the causal curve of record at interactions; T-bbs-singular-lines-type-unique set done (closed by b54fa986)
- planned: T-bbs-s6-ghnongh
- gates: roadmap ✓, registers ✓, atlas ✓ (no Lean)
- next: T-bbs-futpast-converse, T-bbs-s6-stable-defs, T-bbs-s6-cauchy-defs

## 2026-11-29 13:30 · wave of 3 · T-bbs-futpast-converse, T-bbs-s6-stable-defs, T-bbs-s6-cauchy-defs
- T-bbs-futpast-converse: germ independence and the converse of the local futures with no hypothesis (DEC-269 (b)); bbsprop:classising partial (link half); audit minor (fixed)
- T-bbs-s6-stable-defs: bbsdef:two_lorentzian_metrics_same and bbsdef:lorentzian_metric_stably_causal marked (DEC-259 (c)); bbsthm:stabletime the named input BEE96StableTime, unmarked; warning (audit): the relational domination is strictly weaker than the tangent one, so BEE96StableTime may claim more than [BEE96]; T-bbs-s6-stable must restrict its witness (smooth metrics, tangent domination) or take a ruling before assuming it; audit minor (fixed)
- T-bbs-s6-cauchy-defs: bbsdef:space_like_surface_cauchy_surface and bbsdef:singular_ads_spacetime_globally marked (DEC-269 (a)); audit clean
- bbs ledger: 31 Lean-stated (was 27); lean-gx: 146 strict files, scaffold 7 tagged sorrys in 5 files
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: edae1595 98c5a50a 079efd84 2f301519 (ledgers)
- wall time: 12:57–13:30; agents in parallel: 3
- next: T-bbs-link-determines-converse, T-bbs-interaction-clause (ready); planner after

## 2026-11-29 14:05 · wave of 2 · T-bbs-link-determines-converse, T-bbs-interaction-clause
- T-bbs-link-determines-converse: G p = p′ at light-like apices in either piece (NOTES N13 § 2); the converse of l.850–853 for every pair of apices; LinkDeterminesOpen graduated sorry-free; audit minor (fixed)
- T-bbs-interaction-clause: the causal curve of record through interactions (IsCurveV, DEC-269 (c)); the vertex half of bbslem:CTC; the ⊆ half for M's curves one sorry (scaffold InteractionClauseOpen, germ rigidity for a general Σ′); audit minor (a crossing instance added; fixed)
- lean-gx: 149 strict files, scaffold 7 tagged sorrys in 5 files (InteractionClauseOpen 1 new, LinkDeterminesOpen 1 closed)
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: 6bb359ce fa8ffb34 f346008b (ledgers)
- wall time: 13:14–14:05; agents in parallel: 2
- next: no BBS closer ready: the planner (rigidity for general Σ′, s6-pushoff, s6-ghnongh, s6-closure-lemma, s6-stable with the BEE96 witness restricted, ctc-singular, ads-btz-lines)

## 2026-11-29 14:20 · plan (rule 2, BBS focus)
- ready: T-bbs-s6-ghnongh (closer), T-bbs-s6-pushoff-local (closer, new), T-bbs-interaction-clause-docs (master, docstrings of strict FutPast and CTCOnlyIf pointing at IsCurveV)
- research: papers/bbs/NOTES-3+1.md N14 (germ rigidity for a general Σ′: proved [r] when the holonomy fixes no null vector, open otherwise; the chord push-off; a ghnongh route without an extension lemma; the [BEE96] restriction); T-bbs-vertex-germ-rigidity-general planned (research)
- delegated DEC-270: stable causality relative to a stable class 𝒦 with interposition, BEE96StableTimeIn 𝒦 the only assumed form; T-bbs-s6-stable out of needs-ruling (planned, waits on -pushoff)
- planned: T-bbs-s6-closure-achronal; s6-pushoff on -pushoff-local
- gates: roadmap ✓, registers ✓, atlas ✓ (no Lean)
- next: T-bbs-s6-ghnongh, T-bbs-s6-pushoff-local, T-bbs-interaction-clause-docs

## 2026-11-29 15:20 · wave of 3 · T-bbs-s6-ghnongh, T-bbs-s6-pushoff-local, T-bbs-interaction-clause-docs
- T-bbs-s6-ghnongh: bbsrem:ghnongh marked under delegated DEC-271 (the remark presumes a particle), for every achronal S, stronger than printed; finding: degenerate without a particle; audit minor (fixed)
- T-bbs-s6-pushoff-local: the local push-off near a time-like line, every cone angle (not N14's chords); audit minor (fixed)
- T-bbs-interaction-clause-docs (master): FutPast and CTCOnlyIf docstrings point at IsCurveV; no statement changed
- kb: five T-bbs-s6-ghnongh entries first titled « lean-gx » by a prefix in the proposals; re-added as 0440–0444 before the commit
- delegated DEC-270, DEC-271; lean-gx: 151 strict files, scaffold 7 tagged sorrys in 5 files; bbs ledger 32 Lean-stated
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: d693e715 cb71946d 49a9ef10 76476943 (ledgers)
- wall time: 14:19–15:20; agents in parallel: 2
- next: no BBS closer ready: the planner (s6-pushoff global, s6-closure-achronal, s6-stable, vertex-germ-rigidity-general research, ctc-singular, ads-btz-lines)

## 2026-11-29 15:35 · plan (rule 2, BBS focus)
- ready (closer, lean-gx): T-bbs-s6-pushoff (global, single regular curve), T-bbs-s6-stablecausal (new: StableClass, bbsrem:stablecausal, the restriction half of bbslem:singstable), T-bbs-ads-cover-causality (new: ũAdS as a regular κ-structure with its Causality)
- research: papers/bbs/NOTES-3+1.md N15 (the global push-off route, dom_sub, the causality on ũAdS₃, a gap in DEC-267 (d): liftQ = 1 on 𝒮 makes the slices jump)
- delegated DEC-272: dom_sub added to the stable class (amends DEC-270), the push-off's single-curve conclusion, the extended curves of Σ by a positive radius (amends DEC-267 (d))
- planned: s6-closure-achronal (route written), s6-stable (the « if » half), ads-btz-lines (on -ads-cover-causality), ctc-singular
- gates: roadmap ✓, registers ✓, atlas ✓ (no Lean)
- next: T-bbs-s6-pushoff, T-bbs-s6-stablecausal, T-bbs-ads-cover-causality (taken in place of T-arch-package-leases under the BBS focus)

## 2026-11-29 16:00 · wave of 3 · T-bbs-s6-pushoff, T-bbs-s6-stablecausal, T-bbs-ads-cover-causality
- T-bbs-s6-pushoff: the global push-off, one regular time-like curve inside every open U, every cone angle (DEC-272 (b)); audit minor (fixed)
- T-bbs-s6-stablecausal: stable classes with dom_sub (DEC-272 (a)); bbsrem:stablecausal's argued direction; the restriction half of bbslem:singstable; both unmarked; OQ-175 (author) on « still valid »; audit minor (fixed)
- T-bbs-ads-cover-causality: ũAdS₃ as a regular κ-structure with a chronological Causality ordered by θ; audit minor (fixed)
- new OQ-175 (OPEN, the author's): does bbsrem:stablecausal claim only the argued direction
- lean-gx: 154 strict files, scaffold 7 tagged sorrys in 5 files; bbs ledger 33 Lean-stated
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: d9c7c407 6143c3a6 d85c58ae 4fc7f376 (ledgers)
- wall time: 15:24–16:00; agents in parallel: 3
- next: no BBS closer ready: the planner (s6-closure-achronal on the push-off, s6-stable « if », ads-btz-lines on the new Causality, ctc-singular under DEC-272 (c))

## 2026-11-29 16:15 · plan (rule 2, BBS focus)
- ready (closer, lean-gx): T-bbs-s6-closure-achronal (the achronality half, on the push-off), T-bbs-ads-conjugate (new: c₊ as first conjugate points), T-bbs-s6-cauchy-embedding (new: three § 6.5 rows split off -s6-extension)
- correction: DEC-266 (c) (delegated, mine) misread c₊ as X ∩ P^⊥; the paper defines it as the first conjugate points; corrected by DEC-273 (a); the kPerp theorems stay true, their prose to be fixed by T-bbs-ads-conjugate
- research: papers/bbs/NOTES-3+1.md N16 (c₊; the Cauchy-embedding route; what stops the « if » of singstable; the rays of bbslem:CTC)
- planned: s6-stable « if » needs a reading (class members with a local form, or a named cited input); ctc-singular via a new SingularLineCurves step; ads-btz-lines on -ads-conjugate, the gluing still unrouted
- delegated DEC-273 (a correction and the Cauchy-embedding readings); OQ-175 untouched (the author's)
- gates: roadmap ✓, registers ✓, atlas ✓ (no Lean)
- next: T-bbs-s6-closure-achronal, T-bbs-ads-conjugate, T-bbs-s6-cauchy-embedding

## 2026-11-29 16:45 · wave of 3 · T-bbs-s6-closure-achronal, T-bbs-ads-conjugate, T-bbs-s6-cauchy-embedding
- T-bbs-s6-closure-achronal: the closure of a set achronal in M* is achronal in M, every cone angle; edgelessness open; audit minor (a non-degenerate instance added; fixed)
- T-bbs-ads-conjugate: c₊ as the first conjugate points (DEC-273 (a), correcting DEC-266 (c)); AdSGeodesics prose corrected (12 patches, prose only); audit minor (fixed)
- T-bbs-s6-cauchy-embedding: bbsdef:isometric_embedding_cauchy_embedding and bbsdef:maximal_cauchy_embedding_singular marked (DEC-273 (b)); the image remark partial; audit minor (fixed)
- lean-gx: 157 strict files, scaffold 7 tagged sorrys in 5 files; bbs ledger 35 Lean-stated (was 33)
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: 3d44168c c824c0ce 2b80e412 14ed9f09 (ledgers)
- wall time: 15:57–16:45; agents in parallel: 3
- next: no BBS closer ready: the planner (closure-lemma edgelessness, ads-btz-lines on ads-conjugate, s6-stable « if », ctc-singular via SingularLineCurves, s6-extension rest)

## 2026-11-29 16:55 · plan (rule 2, BBS focus)
- ready (closer, lean-gx): T-bbs-ads-cover-futures (the futures of ũAdS₃ by the hemisphere identity), T-bbs-ctc-line-curves (closed curves inside a ray are constant), T-bbs-s6-causalconvex (bbslem:causalconvex), T-bbs-s6-restrict (restriction to an open set; waits for a slot)
- research: papers/bbs/NOTES-3+1.md N17 (convexity, restriction, the hemisphere identity and a likely imprecision at l.473–478, ray curves, why edgelessness waits, a coincide route)
- planned: T-bbs-ads-btz-domain, T-bbs-s6-coincide, T-bbs-s6-line-time; closure-lemma edgelessness now on -s6-line-time
- delegated DEC-274 (the convexity hypotheses, the restriction of record, curves inside a ray); OQ-175 untouched
- gates: roadmap ✓, registers ✓, atlas ✓ (no Lean)
- next: T-bbs-ads-cover-futures, T-bbs-ctc-line-curves, T-bbs-s6-causalconvex

## 2026-11-29 17:25 · wave of 3 · T-bbs-ads-cover-futures, T-bbs-ctc-line-curves, T-bbs-s6-causalconvex
- T-bbs-ads-cover-futures: the futures of ũAdS₃ exactly (I⁺ = {d < Δθ}, J⁺ = {d ≤ Δθ}); two refutations of the printed text, audited genuine: l.473–474 and l.478 omit the lifted planes over p^⊥ (in the future, in E(p), in no 𝒜_n); corrected forms add them; in background prose with no ledger label, so not in the restatement register (worth the author's eye); audit minor (fixed)
- T-bbs-ctc-line-curves: closed causal curves inside a singular ray are constant, every κ; the rays half of ctc-singular is assembly; audit minor (fixed)
- T-bbs-s6-causalconvex: bbslem:causalconvex marked (DEC-274 (a)); reaches lean-causal through GX.BTZ.CBG (worklist: a GX/Lorentz bridge; tools/import_gate.py reports an undeclared BBS → Lorentzian edge); audit minor (fixed)
- lean-gx: 160 strict files, scaffold 7 tagged sorrys in 5 files; bbs ledger 36 Lean-stated (was 35)
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: 1df03e62 a73dc975 844daa3a 73189228 (ledgers)
- wall time: 16:44–17:25; agents in parallel: 3
- next: T-bbs-s6-restrict ready; the planner (ctc-singular assembly, ads-btz-domain on cover-futures, s6-line-time, s6-coincide)

## 2026-11-29 17:40 · plan (rule 2, BBS focus)
- ready (closer, lean-gx): T-bbs-ctc-singular (the rays part, curves avoiding the vertex), T-bbs-ads-btz-domain (E between c̃ and c̃₊ and its three printed pieces), with T-bbs-s6-restrict
- research: papers/bbs/NOTES-3+1.md N18 (the closed-radius reading; E(c̃); bbscor:bordgh is not a property of causally convex sets in general, a Minkowski diamond shows it, but holds for a Cauchy image; coincide reduced to a connectedness lemma)
- the AdS refutations of l.473–478 sit in sub:backgroundads, under no ledger label; they stay background-prose findings (journal, Lean, commit)
- planned: T-bbs-ctc-vertex, T-bbs-s6-bordgh
- delegated DEC-275 (the closed radius, amending DEC-272 (c); the btz-domain normalisation); OQ-175 untouched
- gates: roadmap ✓, registers ✓, atlas ✓ (no Lean)
- next: T-bbs-ctc-singular, T-bbs-s6-restrict, T-bbs-ads-btz-domain

## 2026-11-29 18:00 · wave of 3 · T-bbs-ctc-singular, T-bbs-s6-restrict, T-bbs-ads-btz-domain
- T-bbs-ctc-singular: closed causal curves of e(Σ) off the vertex ⇔ extended closed curves of Σ (DEC-275 (a)); the dS conclusion only for curves meeting no ray, no closed curve entering a ray built; bbslem:CTC partial; audit minor (fixed)
- T-bbs-s6-restrict: restriction to an open set (DEC-274 (b)); the slab, the library's first Cauchy embedding not onto; a proper instance of bbslem:causalconvex; audit clean
- T-bbs-ads-btz-domain: E between c̃ and c̃₊ exactly the two wedges and the plane θ = π/2; l.487–491 exact as printed; audit minor (fixed)
- lean-gx: 163 strict files, scaffold 7 tagged sorrys in 5 files; bbs ledger 36 Lean-stated
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: 87e38f24 3bbd0be7 ca7e2af6 d3e32b89 (ledgers)
- wall time: 17:26–18:00; agents in parallel: 3
- next: no BBS closer ready: the planner (s6-bordgh on restrict, s6-line-time, s6-coincide, ctc-vertex, ads-btz-lines gluing)

## 2026-12-04 10:55 · plan (BBS, twelfth)
- planner (interrupted 2026-11-29 by the weekly API limit, resumed 2026-12-04): T-bbs-s6-bordgh ready (push-up as a hypothesis); new ready T-bbs-s6-regconnected, T-bbs-s6-surface-rigidity; new planned T-bbs-s6-pushup; T-bbs-s6-coincide refined, depends on the two new ones; NOTES N19
- delegated ruling DEC-276: (a) bordgh carries LocallyPushUp and S ⊆ Z⁻ ∩ Z⁺; (b) its domain clause as three inclusions, the printed equality a corollary; (c) coincide factorised through surface rigidity and RegConnected
- left: T-bbs-s6-line-time (chart of a neighbourhood), T-bbs-ctc-vertex (mixed IsCurveV case), ads-btz-lines (no gluing of κ-structures: infrastructure); OQ-175 the author's
- ledger debt the planner found: bbslem:CTC, bbsthm:stabletime, bbslem:singstable, bbsrem:cauchy_embedding_image_cauchy, bbslem:closure_closed_edgeless_achronal, bbsrem:defined_cauchy_surfaces_smooth, bbsrem:open_domain_intersection_future have strict Lean not yet curated; stale blocked_on naming T-bbs-layer-home / DEC-214
- gates: roadmap ✓, registers ✓, atlas ✓ (no Lean)
- next: T-bbs-s6-regconnected, T-bbs-s6-surface-rigidity, T-bbs-s6-bordgh (lean-gx, disjoint)

## 2026-12-04 11:40 · wave of 3 · T-bbs-s6-regconnected, T-bbs-s6-surface-rigidity, T-bbs-s6-bordgh
- T-bbs-s6-regconnected: connected regular part of small neighbourhoods of every singular-line point (every κ, every link type) and every singular point of a particle structure; audit clean
- T-bbs-s6-surface-rigidity: an element of G_κ fixing a point and a tangent hyperplane (any causal type, every κ and d) is 1; the isometric-embedding corollary; audit clean
- T-bbs-s6-bordgh: bbscor:bordgh closed and marked under DEC-276 (a), (b); findings: l.2645's general claim fails (Minkowski diamond), the printed equality imprecise when S± empty; audit minor (docstrings, fixed)
- lean-gx: 166 strict files; bbs ledger: bordgh proved; bbslem:coincide now waits only on its assembly T-bbs-s6-coincide
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's: OQ-116, OQ-120, OQ-131 not OPEN)
- commits: e6a280e4 ffcb99a0 e2f47707 afc88342 (ledgers)
- wall time: 10:51–11:40; agents in parallel: 3
- next: no BBS closer ready; T-bbs-s6-coincide (its lemmas done) and T-bbs-s6-pushup need the planner; ledger curation debt (seven bbs rows with strict Lean uncurated)

## 2026-12-04 12:05 · plan (BBS, thirteenth) and bbs curation
- planner: T-bbs-s6-coincide ready (general form: two isometric embeddings agreeing on a Cauchy surface of record are equal, κ = −1, particle structures); new ready T-bbs-ads-cover-static (ũAdS₃ as lean-causal's static spacetime, push-up), T-bbs-s6-chronal-neighbours (every point of a particle structure in Z⁻ ∩ Z⁺; bordgh without hZ); new planned T-bbs-s6-pushup-regular, T-bbs-s6-image-cauchy; T-bbs-s6-pushup re-scoped to the line points; NOTES N20
- delegated ruling DEC-277: bbslem:coincide of record in the general form above, the printed lemma its corollary
- curation (master, from the planner's proposals): bbslem:CTC, bbsthm:stabletime, bbslem:singstable, bbsrem:cauchy_embedding_image_cauchy, bbslem:closure_closed_edgeless_achronal, bbsrem:open_domain_intersection_future curated partial with their strict decls; bbsrem:defined_cauchy_surfaces_smooth has no Lean (re-pointed only); every stale T-bbs-layer-home / DEC-214 blocker dropped or re-pointed
- found: the bbs ledger.json had not been re-curated (tools/ledger_curate.py) since several waves, so curation.toml edits (bordgh's bucket among them) were not in the ledger; applied now. One bbslem:CTC finding (l.1080, in the proof, « imprecise, not refuted ») was worded « wrong as written », a restate trigger: reworded; the closure row leaves the helper not_lt_of_mem_closure out of decls (not a refutation). restate detect bbs: 0 unregistered
- gates: roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- next: T-bbs-s6-coincide, T-bbs-ads-cover-static, T-bbs-s6-chronal-neighbours (lean-gx, disjoint)

## 2026-12-04 12:30 · wave of 3 · T-bbs-s6-coincide, T-bbs-ads-cover-static, T-bbs-s6-chronal-neighbours
- T-bbs-s6-coincide: bbslem:coincide closed and marked under DEC-277 (stronger than printed: the target's Cauchy clause and global hyperbolicity unused); audit minor (docstring scope, fixed). No κ = −1 Cauchy surface of record exists in the library yet: the κ = −1 statement is non-vacuous in principle (it applies to every open set of ũAdS₃) but has no Lean instance; AUDIT-1 gives the route (the slice θ = 0 of ũAdS₃ in its domain of dependence)
- T-bbs-ads-cover-static: ũAdS₃ is lean-causal's static spacetime over the round hemisphere; push-up in every open set; audit clean
- T-bbs-s6-chronal-neighbours: every point of a particle structure in Z⁻ ∩ Z⁺ (κ = −1); bordgh without hZ for particle targets; audit clean
- lean-gx: 169 strict files; the bbs ledger re-curated with ledger_curate at every rebuild
- bookkeeping: the first status commit (058bc22c) went out with coincide still active (roadmap check refused it: extension1/2 blockers named T-bbs-s6-coincide); blockers re-pointed and coincide set done in the follow-up commit
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: 2d3a81ef 707d614d 594c9f3a 856710a7 (ledgers) 058bc22c
- wall time: 11:38–12:35; agents in parallel: 3
- next: no BBS closer ready: the planner (a κ = −1 Cauchy surface of record, the AUDIT-1 route of T-bbs-s6-coincide; T-bbs-s6-pushup-regular now that ũAdS₃ has push-up; T-bbs-s6-image-cauchy; T-bbs-s6-pushup at line points)

## 2026-12-04 12:20 · plan (BBS, fourteenth)
- planner: ready T-bbs-s6-image-cauchy (re-scoped: closedness through an ordered inextensible extension, no push-up), T-bbs-s6-pushup-regular, new T-bbs-ads-domain-cauchy (the slice t = 0 a Cauchy surface of {|t| < f} in a static spacetime, f 1-Lipschitz; ũAdS₃ instance; in GX/Lorentz for the DEC-33 gate); new planned T-bbs-ads-slice-spacelike, T-bbs-ads-cauchy-record (the first κ = −1 Cauchy surface of record, AUDIT-1 of T-bbs-s6-coincide); NOTES N21
- delegated ruling DEC-278: bbsrem:cauchy_embedding_image_cauchy of record for particle targets at κ = −1, no closedness, acausality or push-up hypothesis
- curation: the image-cauchy row's blocker re-pointed
- gates: roadmap ✓, registers ✓, atlas ✓ (no Lean)
- next: T-bbs-s6-image-cauchy, T-bbs-s6-pushup-regular, T-bbs-ads-domain-cauchy

## 2026-12-04 13:05 · wave of 3 · T-bbs-s6-image-cauchy, T-bbs-s6-pushup-regular, T-bbs-ads-domain-cauchy
- T-bbs-s6-image-cauchy: bbsrem:cauchy_embedding_image_cauchy closed and marked under DEC-278 (no closedness, acausality or push-up hypothesis); ordered inextensible extension of causal curves; audit minor (citations, fixed); no κ = −1 Cauchy embedding instance yet (disclosed)
- T-bbs-s6-pushup-regular: push-up on the whole regular part at κ = −1; bordgh with no added hypothesis for targets with no singular point; audit minor (docstrings, fixed)
- T-bbs-ads-domain-cauchy: the static-domain Cauchy lemma and the slice θ = 0 of ũAdS₃ (lean-causal form; GX/Lorentz); audit clean
- lean-gx: 172 strict files
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: 261b4c64 d4387236 4a5d5f3d c3cd97e2 (ledgers)
- wall time: 12:10–13:05; agents in parallel: 3
- next: T-bbs-ads-slice-spacelike (planned, fully specified) and T-bbs-ads-cauchy-record (the first κ = −1 Cauchy surface of record and the instances of coincide, image-cauchy, bordgh_of_sing_eq_empty) need the planner to be made ready; T-bbs-s6-pushup at line points

## 2026-12-04 13:15 · plan (BBS, fifteenth)
- planner: ready T-bbs-ads-slice-spacelike (the slice θ = 0 of ũAdS₃ space-like and acausal), new ready T-bbs-s6-restrict-cauchy (the slab proof factorised: a Cauchy surface of an open set of a regular structure is one of record of the restriction, every κ); T-bbs-ads-cauchy-record refined (on restrict-cauchy); new planned T-bbs-ads-cauchy-embedding (the first κ = −1 Cauchy embedding not onto, nested static domains; κ = −1 instances of image-cauchy, bordgh, causalconvex, coincide); NOTES N22
- not ready: T-bbs-ctc-vertex (no trapping clause at ray points), T-bbs-s6-pushup at line points and T-bbs-s6-line-time (open as before); only two slots filled
- no delegated ruling needed; curation: an image-cauchy note re-pointed
- gates: roadmap ✓, atlas ✓ (no Lean)
- next: T-bbs-ads-slice-spacelike, T-bbs-s6-restrict-cauchy

## 2026-12-04 13:30 · wave of 2 · T-bbs-s6-restrict-cauchy, T-bbs-ads-slice-spacelike
- T-bbs-s6-restrict-cauchy: a Cauchy surface of an open set with no singular point is one of record of the restriction, every κ (more general than planned); transport along every open W; audit clean
- T-bbs-ads-slice-spacelike: every slice θ = c of ũAdS₃ is a space-like, acausal surface; audit clean
- lean-gx: 174 strict files
- bookkeeping: a zsh quoting slip made the first ledger commit (27c8121d) precede the two Lean commits; the ledgers were rebuilt after them (11c91674); nothing was pushed in between
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: 989facf1 c66f3803 11c91674 (ledgers)
- wall time: 12:48–13:30; agents in parallel: 2
- next: T-bbs-ads-cauchy-record (its dependencies now done) needs the planner to move it to ready, then T-bbs-ads-cauchy-embedding

## 2026-12-04 13:45 · plan (BBS, sixteenth)
- planner: ready T-bbs-ads-cauchy-record (one call of isCauchySurfaceFor_restrictOpens_of_sing_eq_empty, generalised to every open U ⊇ slice in which it is Cauchy; the first κ = −1 IsCauchySurfaceFor and IsGloballyHyperbolic, and coincide applied), new ready T-bbs-ads-static-domains (adsStaticDomainOf f, the nested sub-domain V, causality of restricted Causalities; GX/Lorentz); T-bbs-ads-cauchy-embedding refined (on both); NOTES N23
- not ready (no honest route): s6-pushup at line points, s6-line-time, closure edgelessness, ctc-vertex, btz gluing
- no delegated ruling; curation: an image-cauchy note re-pointed
- gates: roadmap ✓, atlas ✓ (no Lean)
- next: T-bbs-ads-cauchy-record, T-bbs-ads-static-domains (dispatched with --owner closer, BBS focus; five non-BBS master/builder targets fill the default wave first)

## 2026-12-04 14:00 · wave of 2 · T-bbs-ads-cauchy-record, T-bbs-ads-static-domains
- T-bbs-ads-cauchy-record: the library's first κ = −1 Cauchy surface of record (θ = 0 in the static domain of ũAdS₃), the first κ = −1 globally hyperbolic structure, and bbslem:coincide's general form instantiated at κ = −1; audit minor (citations, fixed)
- T-bbs-ads-static-domains: the static domains {|θ| < f} of ũAdS₃ with Cauchy slice, the strictly smaller V, causality of restricted Causalities; audit minor (docstring contract, fixed)
- lean-gx: 176 strict files
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: 98de31a2 2053b19e 4cb25669 (ledgers)
- wall time: 13:10–14:00; agents in parallel: 2
- next: T-bbs-ads-cauchy-embedding (its two prerequisites done) needs the planner to move it to ready: the first κ = −1 Cauchy embedding not onto, and κ = −1 instances of image-cauchy, bordgh, causalconvex and coincide's printed form

## 2026-12-04 14:10 · plan (BBS, seventeenth)
- planner: ready T-bbs-ads-cauchy-embedding (not split: every clause one call of a named lemma; general V ≤ U form, instance adsStaticSubdomain ≤ adsStaticDomain at c = 0), new ready T-bbs-kstructure-quotient (quotient of a singular κ-structure by a group acting by isomorphisms, properly discontinuously, freely off sing; instance ũAdS₃/⟨adsDeck 1⟩; the first piece of the btz gluing); new planned umbrella T-bbs-s45-hs-classification (no closer-sized first piece: Poincaré–Hopf for line fields, Poincaré–Bendixson, cone-surface length minimisation, Schlenker 1.3 all absent); T-bbs-ads-btz-lines refined; NOTES N24
- no delegated ruling (the quotient a free definitional choice, DEC-213); curation: two btz blockers re-pointed
- gates: roadmap ✓, atlas ✓ (no Lean)
- next: T-bbs-ads-cauchy-embedding, T-bbs-kstructure-quotient

## 2026-12-04 14:15 · wave of 2 · T-bbs-ads-cauchy-embedding, T-bbs-kstructure-quotient
- T-bbs-ads-cauchy-embedding: the first κ = −1 Cauchy embedding, not onto; κ = −1 instances of bbsrem:cauchy_embedding_image_cauchy (at the marking slice only), bbscor:bordgh (S± non-empty), bbslem:causalconvex and bbslem:coincide's printed form, closing the non-vacuity gap the coincide and image-cauchy audits disclosed; audit clean
- T-bbs-kstructure-quotient: quotients of singular structures by groups of isomorphisms; ũAdS₃ by a deck transformation and a non-free instance; audit clean (two cosmetic notes); the first piece of the btz gluing; the two btz blockers that named it re-pointed at closure
- lean-gx: 178 strict files
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: 87d92b61 9d05414f 63335463 (ledgers)
- wall time: 13:28–14:20; agents in parallel: 2
- next: the planner (the btz quotient E/⟨γ₀⟩ on the new quotient; the § 6 line-point targets still have no route; § 4–5 needs tools absent from the hub)

## 2026-12-04 14:30 · plan (BBS, eighteenth)
- planner: ready T-bbs-ads-btz-quotient (the static BTZ quotient E/⟨γ₀⟩ on the new quotient construction), T-bbs-kstructure-glue (a singular chart structure on lean-causal's Gluing, with its Hausdorff criterion: the construction behind bbsprop:extension2), T-bbs-classising-assembly (bbsprop:classising's causal half in an arbitrary M); new planned T-bbs-ds-isotropic (the first piece of §§ 4–5: the isotropic line fields of dS²); btz-lines, s6-extension, s45-hs-classification refined; NOTES N25
- scoping of §§ 4–5: the pinned mathlib has no Poincaré–Hopf, Poincaré–Bendixson, winding number, Jordan curve or surface classification; DEC-215 already names them as cited inputs (orbit package orbit-surface-topology, not built); Schlenker's Theorem 1.3 a named-input candidate when bbsthm:converse is attempted
- no delegated ruling; curation: three blockers re-pointed (open_domain_intersection_future, extension2, classising)
- gates: roadmap ✓, atlas ✓ (no Lean)
- next: T-bbs-ads-btz-quotient, T-bbs-kstructure-glue, T-bbs-classising-assembly

## 2026-12-04 14:45 · wave of 3 · T-bbs-ads-btz-quotient, T-bbs-kstructure-glue, T-bbs-classising-assembly
- T-bbs-ads-btz-quotient: the static BTZ quotient E/⟨γ₀⟩ as a Hausdorff singular AdS structure; the action read as the unique lift of γ₀ (audit: the only sensible reading); audit minor (fixed)
- T-bbs-kstructure-glue: gluing singular structures along open embeddings with Sbierski's Hausdorff criterion; ũAdS₃ instances both ways; audit minor (fixed)
- T-bbs-classising-assembly: bbsprop:classising's causal half in an arbitrary M at singular-line points; row still partial (vertex half, link half); audit clean
- lean-gx: 181 strict files; blockers naming the three targets swept before closure
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: b4ec7588 0c264611 8c8be112 1e8fb7e5 (ledgers)
- wall time: 13:55–14:45; agents in parallel: 3
- next: the planner (T-bbs-ds-isotropic is fully specified; T-bbs-s6-extension on the gluing; T-bbs-ads-btz-lines' fundamental domain)

## 2026-12-04 15:00 · plan (BBS, nineteenth)
- planner: ready T-bbs-ds-isotropic (the isotropic line fields of dS², the first piece of §§ 4–5), new ready T-bbs-s6-extension-order (the order on extensions of a marked spacetime, antisymmetric up to isometry through coincide; IsMaximalFor as a maximal class), new ready T-bbs-ads-btz-topology (E/⟨γ₀⟩ ≃ₜ strip × circle, the printed annulus × ℝ); T-bbs-s6-extension and T-bbs-ads-btz-lines refined; NOTES N26 (the union of an uncountable chain is not second countable without the splitting: a gap in a « straightforward verification », not a refutation)
- not targets: the vertex half of bbsprop:classising (no route); extension2's maximal sub-extension (needs Zorn and the chain bound)
- no delegated ruling (the class of extensions a definitional choice, DEC-213); curation: three blockers re-pointed, naming the new files rather than the ready targets
- gates: roadmap ✓, atlas ✓ (no Lean)
- next: T-bbs-ds-isotropic, T-bbs-s6-extension-order, T-bbs-ads-btz-topology

## 2026-12-04 15:10 · wave of 3 · T-bbs-ads-btz-topology, T-bbs-s6-extension-order, T-bbs-ds-isotropic
- T-bbs-ads-btz-topology: E/⟨γ₀⟩ ≃ₜ open annulus × ℝ, the printed claim confirmed; audit clean
- T-bbs-s6-extension-order: the order on Cauchy extensions, antisymmetric up to isometry; finding in the proof (l.2675–2676 uses coincide twice); audit clean
- T-bbs-ds-isotropic: the isotropic line fields of dS² and their plaques, the first piece of §§ 4–5; audit major round 1 (a name clash with HSAntipodal that only the whole scaffold root shows), clean round 2
- lean-gx: 184 strict files
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: b7f7ea7b 4f369a4c ba4557c2 20ce3b18 (ledgers)
- wall time: 14:20–15:10; agents in parallel: 3
- next: the planner (Zorn and the chain bound of T-bbs-s6-extension; the singular-point extension of the isotropic foliation; the BTZ fundamental domain)

## 2026-12-04 15:20 · plan (BBS, twentieth)
- planner: ready T-bbs-s6-extension-zorn (Zorn on Cauchy extensions through lean-causal's AbstractDev, bbsprop:extension1 under two carried hypotheses, SeqBound and CountableCofinality), T-bbs-kstructure-family-glue (gluing a family of singular structures; the sequence case), T-bbs-ads-btz-fundamental (the fundamental domain W̄ ∖ P₁ in rapidity coordinates); planned T-bbs-s6-extension-seq, T-bbs-ds-isotropic-foliation; T-bbs-s6-extension and T-bbs-ads-btz-lines refined; NOTES N27 (a chain of extensions bounded in the second-countable class has countable cofinality: the paper's « straightforward verification » carries exactly that, a gap in the proof)
- not ready: the vertex half of bbsprop:classising; ℬ ≅ S² × ℝ
- no delegated ruling now; curation updates queued for when the files land
- gates: roadmap ✓, atlas ✓ (no Lean)
- next: T-bbs-s6-extension-zorn, T-bbs-kstructure-family-glue, T-bbs-ads-btz-fundamental

## 2026-12-04 15:45 · wave of 3 · T-bbs-s6-extension-zorn, T-bbs-kstructure-family-glue, T-bbs-ads-btz-fundamental
- T-bbs-s6-extension-zorn: bbsprop:extension1 under two named hypotheses, together equivalent to the paper's unproved chain bound (l.2672–2673); no instance yet (disclosed; the audit judged it acceptable partial progress, no non-vacuity claim); audit minor (fixed)
- T-bbs-kstructure-family-glue: gluing a family of singular structures, the sequence case and its ũAdS₃ instance; audit minor (fixed)
- T-bbs-ads-btz-fundamental: the BTZ fundamental domain W̄ ∖ P₁ and W a component of the cut; finding l.1381 imprecise (closure in E); audit minor (fixed)
- lean-gx: 187 strict files; the planner's three queued curation blockers applied
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: 4fcee779 b1105551 d871e826 069c4dbb (ledgers)
- wall time: 14:55–15:45; agents in parallel: 3
- next: the planner (T-bbs-s6-extension-seq: SeqBound through the family gluing; T-bbs-ds-isotropic-foliation is fully specified)

## 2026-12-04 16:00 · plan (BBS, twenty-first)
- planner: ready T-bbs-s6-extension-seq-union (the union of an increasing sequence of extensions: Hausdorff, second countable, particle, its forced Causality, the marking space-like and acausal), T-bbs-ads-btz-other-component (the other component D of the BTZ cut), T-bbs-ds-isotropic-foliation (the global foliation); T-bbs-s6-extension-seq refined (Cauchy clause, SeqBound), new planned T-bbs-s6-static-maximal (a top extension for the static domain needs an inextensibility lemma and uniqueness of the maximal development, neither in the hub); NOTES N28
- finding: the Causality of an extension is forced by the Cauchy clause (no choice); the real residual is the members' causality
- delegated ruling DEC-279: the class for the sequence bound carries D.IsCausal, « maximal » relative to it
- curation: the extension1 blocker re-pointed
- gates: roadmap ✓, registers ✓, atlas ✓ (no Lean)
- next: T-bbs-s6-extension-seq-union, T-bbs-ads-btz-other-component, T-bbs-ds-isotropic-foliation

## 2026-12-04 16:20 · wave of 3 · T-bbs-s6-extension-seq-union, T-bbs-ads-btz-other-component, T-bbs-ds-isotropic-foliation
- T-bbs-s6-extension-seq-union: the union of an increasing sequence of Cauchy extensions with its forced Causality; audit minor (a non-constant instance added)
- T-bbs-ads-btz-other-component: the other component D of the BTZ cut, connected, by a route other than N28 § 4; audit minor (a witness added)
- T-bbs-ds-isotropic-foliation: the global foliation by arcs; the planner's full-plaque relation depends on the atlas (renamed so restate.py does not read it as a refutation of the paper); audit minor (fixed)
- lean-gx: 190 strict files
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: 90ef94f2 bd7b675c 03dc13e6 d43ac63e (ledgers)
- wall time: 15:30–16:20; agents in parallel: 3
- next: the planner (T-bbs-s6-extension-seq: the union's Cauchy clause and SeqBound under DEC-279)

## 2026-12-04 16:30 · plan (BBS, twenty-second)
- planner: ready T-bbs-s6-extension-seq (the union's Cauchy clause, SeqBound for DEC-279's class, bbsprop:extension1 modulo CountableCofinality alone), new ready T-bbs-ads-tachyon-regular (the tachyon spacetime off its lines: D glued to a strip around P₁ by γ₀; the same for W gives ℬ's regular part), new ready T-bbs-ds-isotropic-orient (the time orientation of the isotropic leaves; leaves totally ordered without CCC); btz-lines and s45-hs-classification refined; NOTES N29
- delegated ruling DEC-280: (a) the tachyon gluing map of record, (b) the time orientation of record of an isotropic leaf
- not ready: the singular lines of glued spaces (no chart at a line point), the isotropic extension at degree-2 points, static maximality
- gates: roadmap ✓, registers ✓, atlas ✓ (no Lean)
- next: T-bbs-s6-extension-seq, T-bbs-ads-tachyon-regular, T-bbs-ds-isotropic-orient

## 2026-12-04 16:50 · wave of 3 · T-bbs-s6-extension-seq, T-bbs-ads-tachyon-regular, T-bbs-ds-isotropic-orient
- T-bbs-s6-extension-seq: SeqBound for DEC-279's class; bbsprop:extension1 now rests on CountableCofinality alone; audit minor (fixed)
- T-bbs-ads-tachyon-regular: the tachyon spacetime and ℬ off their lines by gluing along γ₀; the picture map a quotient map; roadmap's δ ≤ ζ too weak for W (2δ ≤ ζ); audit clean
- T-bbs-ds-isotropic-orient: the leaves' time orientation, a partial order without CCC; totality needs Hausdorffness (planner's note overstated); audit minor
- lean-gx: 193 strict files; the queued extension1 blocker applied
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's)
- commits: 7987e4f2 d33604ad 1f77bb11 8b09f7cd (ledgers)
- wall time: 16:00–16:50; agents in parallel: 3
- next: the planner (CountableCofinality, a chart at a singular line of a glued space, the HS quotient for a Misner instance)
- correction (16:58): the wave's status commit d67c1eed went out with a new papers-check red (bbs ledger: GX.SingularChartStructure.seqStructure_isCauchySurfaceFor curated under the wrong namespace; it lives in ExtensionFor); the wave script ran the gate but did not stop on a new red. Fixed in the next commit; papers-check back to only the known restate red.

## 2026-12-04 17:05 · plan (BBS, twenty-third)
- planner: a route to CountableCofinality (not from the paper): chain union as a family gluing, CountableCofinality ⟺ chain unions second countable, Geroch for the regular part through the developing map into ũAdS₃ (lean-causal's DEC-49 core), countably many singular lines through the Cauchy surface; the one missing piece is the global development of a singular line (each component of sing the range of an inextensible causal curve)
- ready: T-bbs-s6-extension-chain (the inverse limit of any chain; CountableCofinality ⟺ chain unions second countable), T-bbs-s6-geroch-regular (a connected Hausdorff regular κ = −1 structure is second countable), T-bbs-hs-quotient-misner (HS quotients through the (G, X) quotient; a Misner-type quotient of dS² with a closed null leaf where hasCCC_of_isoFutArc_cycle fires)
- planned: T-bbs-ds-isotropic-total, T-bbs-s6-line-inextensible, T-bbs-s6-geroch-lines, T-bbs-s6-countable-cofinality, T-bbs-ads-wedge-chart; NOTES N30
- delegated ruling DEC-281: the HS quotient of record is the (G, X) quotient through the field-for-field identification
- curation: extension1 and proof_above_sketchy_example blockers re-pointed
- gates: roadmap ✓, registers ✓, atlas ✓ (no Lean)
- next: T-bbs-s6-extension-chain, T-bbs-s6-geroch-regular, T-bbs-hs-quotient-misner

## 2026-12-04 17:35 · wave of 3 · T-bbs-s6-extension-chain, T-bbs-s6-geroch-regular, T-bbs-hs-quotient-misner
- T-bbs-s6-extension-chain: the inverse limit of any chain; CountableCofinality ⟺ every chain union second countable; audit minor (fixed)
- T-bbs-s6-geroch-regular: Geroch for regular κ = −1 structures (and for (G, X)-manifolds with a normed covering); the first IsAnalyticAction instance on G_κ; audit clean
- T-bbs-hs-quotient-misner: HS quotients; a Misner quotient of dS² on which the CCC lemma fires, showing l.2044's « no CCC » is needed; audit minor (fixed)
- lean-gx: 196 strict files
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's); the gate was read before statuses and push
- commits: 541bb4e5 caba6d82 d06cda6d a3dc3fcd (ledgers)
- wall time: 16:45–17:35; agents in parallel: 3
- next: the planner (T-bbs-s6-line-inextensible, the last piece of the CountableCofinality route; T-bbs-ds-isotropic-total)

## 2026-12-04 17:45 · plan (BBS, twenty-fourth)
- planner: ready T-bbs-s6-line-proper-time (chart changes at line points are translations of the proper time θ along the line, the one lemma lean-causal's model-free line development needs), T-bbs-s6-geroch-sing (a connected Hausdorff particle structure: connected regular part, second countable neighbourhoods everywhere, second countable when sing is Lindelöf), T-bbs-ds-isotropic-total (totality of the leaf order under T2); line-inextensible, geroch-lines and countable-cofinality refined (the latter component by component, the chain union need not be connected); NOTES N31
- no delegated ruling
- gates: roadmap ✓, atlas ✓ (no Lean)
- next: T-bbs-s6-line-proper-time, T-bbs-s6-geroch-sing, T-bbs-ds-isotropic-total

## 2026-12-04 18:10 · wave of 3 · T-bbs-s6-line-proper-time, T-bbs-s6-geroch-sing, T-bbs-ds-isotropic-total
- T-bbs-s6-line-proper-time: proper time along a singular line; chart changes are local translations (the form lean-causal's line development reads); the planner's centring clause only modulo 2π; audit minor (fixed)
- T-bbs-s6-geroch-sing: a connected Hausdorff particle structure is second countable iff its singular set is Lindelöf; audit clean
- T-bbs-ds-isotropic-total: leaves linearly ordered on Hausdorff surfaces without CCC; T2 necessary, no-CCC needed only for antisymmetry; audit minor (fixed)
- lean-gx: 199 strict files; the strict GerochRegular and HSIsotropicOrient docstrings updated to point at the new modules
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's); gate read before statuses and push
- commits: 4562457f c58ede59 9c3654d2 c474257d (ledgers)
- wall time: 17:20–18:10; agents in parallel: 3
- next: the planner (T-bbs-s6-line-inextensible: the translation atlas and exists_chronal_line; then geroch-lines and countable-cofinality)

## 2026-12-04 18:20 · plan (BBS, twenty-fifth)
- planner: ready T-bbs-s6-line-chronal (a segment of a time-like singular line parametrised by proper time is a chronal curve of the § 6 Causalities), T-bbs-s6-line-atlas (the translation atlas of A.sing for lean-causal's line development), T-bbs-s6-particle-components (particle structures locally connected; Cauchy surfaces restrict to clopen components); line-inextensible split (the assembly), geroch-lines and countable-cofinality refined; new planned T-bbs-ds-isotropic-spacelike (owner planner: the foliation at degree-2 space-like points, no route yet); NOTES N32
- no delegated ruling; the planner's claim that GX/BBS may import Causal.LineDevelopment directly is to be checked against the DEC-33 gate by the closer (a GX/Lorentz bridge otherwise)
- gates: roadmap ✓, atlas ✓ (no Lean)
- next: T-bbs-s6-line-chronal, T-bbs-s6-line-atlas, T-bbs-s6-particle-components

## 2026-12-04 18:35 · wave of 3 · T-bbs-s6-line-chronal, T-bbs-s6-line-atlas, T-bbs-s6-particle-components
- T-bbs-s6-line-chronal: singular-line segments are chronal curves of the § 6 Causalities; audit clean
- T-bbs-s6-line-atlas: the translation atlas of A.sing and a line development through every singular point (Causal half in GX/Lorentz/LineAtlasBridge.lean; the planner's DEC-33 claim corrected); audit clean
- T-bbs-s6-particle-components: local connectedness, clopen components, Cauchy surfaces restricted to them; audit clean
- lean-gx: 203 strict files
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's); gate read before statuses and push
- commits: d9533454 144bc3b0 ec600ea3 3eea745d (ledgers)
- wall time: 17:55–18:35; agents in parallel: 3
- next: the planner (T-bbs-s6-line-inextensible assembly; then geroch-lines and countable-cofinality)

## 2026-12-04 18:45 · plan (BBS, twenty-sixth)
- planner: ready T-bbs-s6-line-inextensible (the assembly, in GX/Lorentz for DEC-33: chronal inverse charts, exists_chronal_line on A.sing, components Lindelöf and locally onto, each meets a Cauchy surface exactly once), new ready T-bbs-s6-component-count (plain topology: components meeting a second countable Σ once are countably many, T Lindelöf); geroch-lines and countable-cofinality refined (their remaining steps now citations or the two new pieces); NOTES N33
- no delegated ruling
- gates: roadmap ✓, atlas ✓ (no Lean)
- next: T-bbs-s6-line-inextensible, T-bbs-s6-component-count

## 2026-12-04 19:00 · wave of 2 · T-bbs-s6-line-inextensible, T-bbs-s6-component-count
- T-bbs-s6-line-inextensible: the singular lines of a Hausdorff particle structure are inextensible chronal curves; components Lindelöf and locally onto; each meets a Cauchy surface once (model-free instance; κ = −1 form has none yet: no globally hyperbolic singular particle structure); audit minor (fixed)
- T-bbs-s6-component-count: the Lindelöf count as plain topology; audit clean
- lean-gx: 205 strict files
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's); gate read before statuses and push
- commits: d0427d72 c89cf978 a2f7f3b4 (ledgers)
- wall time: 18:15–19:00; agents in parallel: 2
- next: the planner (T-bbs-s6-geroch-lines and T-bbs-s6-countable-cofinality are now assemblies; also a globally hyperbolic singular particle structure, the missing κ = −1 instance)

## 2026-12-04 19:05 · plan (BBS, twenty-seventh)
- planner: ready T-bbs-s6-geroch-lines (A.sing Lindelöf, M second countable: a pure assembly), new ready T-bbs-s6-chain-components (model-free: second countable components plus a second countable Cauchy surface give a second countable space; bbsprop:extension1 for DEC-279's class under « every component of every chain union is second countable »); countable-cofinality refined (the last step); new planned T-bbs-s6-gh-particle (owner planner: a globally hyperbolic singular particle structure at κ = −1; blocked on a vertex reading at a line point of a static cone, shared with the wedge chart); NOTES N34
- no delegated ruling; curation: the extension1 blocker re-pointed
- gates: roadmap ✓, atlas ✓ (no Lean)
- next: T-bbs-s6-geroch-lines, T-bbs-s6-chain-components

## 2026-12-04 19:40 · wave of 2 · T-bbs-s6-geroch-lines, T-bbs-s6-chain-components
- T-bbs-s6-geroch-lines: A.sing Lindelöf for a Hausdorff particle structure with a Cauchy surface; a connected such M is second countable iff its Cauchy surface is; instance on the static AdS base (sing = ∅; the singular case awaits T-bbs-s6-gh-particle); audit clean
- T-bbs-s6-chain-components: model-free (T1, locally connected), second countable components and a second countable Cauchy surface give second countability; CountableCofinality iff every component of every chain union is second countable; audit minor (one SCOPE sentence on the circular adsStepChain instance; fixed by the master)
- curation: bbsprop:extension1 (partial) gains both files; blocker re-pointed at T-bbs-s6-countable-cofinality
- lean-gx: 207 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's), and test_no_model_in_gates which reruns it; gate read before statuses and push
- commits: 837a8470 abdfdb1f b9d9e10b (ledgers last)
- wall time: 18:45–19:40; agents in parallel: 2
- next: the planner (T-bbs-s6-countable-cofinality is planned: discharge the component hypothesis on chain unions)

## 2026-12-04 19:50 · plan (BBS, twenty-eighth)
- planner: T-bbs-s6-countable-cofinality ready (labels bbsprop:extension1, bbsrem:proof_above_sketchy_example; GerochLines per component through ParticleComponents.exists_component); new ready T-bbs-s6-common-sub (the maximal common sub-extension, open sets of e₁.N) and T-bbs-s6-extension-glue (the pair gluing through lean-causal's TwoPiece, in GX/Lorentz); new planned T-bbs-s6-glue-hausdorff (planner) and T-bbs-s6-extension2 (assembly); NOTES N35
- no delegated ruling
- gates: roadmap ✓, atlas ✓ (no Lean)
- next: T-bbs-s6-countable-cofinality, T-bbs-s6-common-sub, T-bbs-s6-extension-glue

## 2026-12-04 20:40 · wave of 3 · T-bbs-s6-countable-cofinality, T-bbs-s6-common-sub, T-bbs-s6-extension-glue
- T-bbs-s6-countable-cofinality: Geroch for Hausdorff particle structures without connectedness; CountableCofinality for DEC-279's class; bbsprop:extension1 and bbsrem:proof_above_sketchy_example closed 2/2, MARKED (DEC-279, delegated DEC-282 for two readings); audit clean
- T-bbs-s6-common-sub: the maximal common sub-extension of two extensions (opens of e₁, Zorn, no countable cofinality); audit clean
- T-bbs-s6-extension-glue: the pair gluing is a causal TwoPiece particle structure; Hausdorff ⇒ an extension above both, and two maximal extensions isometric; bbsprop:extension2 up to the Hausdorffness by maximality; audit minor (an instance docstring; fixed by the master)
- DEC-282 (delegated): the readings of l.2672–2674 and of bbsrem:proof_above_sketchy_example
- lean-gx: 210 strict files
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it; gate read before statuses and push
- commits: 76a47c22 28916ec1 a3871d63 bc62538e (ledgers last)
- wall time: 19:50–20:40; agents in parallel: 3
- next: the planner (T-bbs-s6-glue-hausdorff, owner planner: the Hausdorffness of the gluing by maximality, l.2708–2750; then T-bbs-s6-extension2)

## 2026-12-04 21:05 · plan (BBS, twenty-ninth)
- planner: T-bbs-s6-glue-hausdorff researched (N36: Sbierski's Thm 3.13 over a named interface; one static chart over the spherical cone H_α for the line points) and done; ready T-bbs-s6-corr-common-sub, -germ-ext-regular, -cone-slice-regular, -spherical-cone; planned -no-corresponding, -germ-ext-line, -cone-slice-line, -cbg-causal-inputs (planner), T-bbs-orbit-surface-topology (master); extension2 re-pointed; line-time, pushup, gh-particle refined
- delegated rulings: DEC-283 (the Thm 3.13 route of record for extension2's Hausdorff step), DEC-284 (§ 7 in the programme's scope; T-bbs-s6-uniqueness-remark needs-ruling → planned)
- curation: extension2's blocker names files; the seven § 7 rows point at DEC-284
- gates: roadmap ✓, registers ✓, atlas ✓ (no Lean)
- commits: f1fab9e5 and the status commit
- next: T-bbs-s6-corr-common-sub, -germ-ext-regular, -cone-slice-regular (lean-gx cap 3; spherical-cone the next wave)

## 2026-12-04 21:55 · wave of 3 · T-bbs-s6-corr-common-sub, T-bbs-s6-germ-ext-regular, T-bbs-s6-cone-slice-regular
- T-bbs-s6-corr-common-sub: a common sub-extension is a corresponding pair; the gluing is Hausdorff iff the corresponding set is empty (a static non-Hausdorff instance); KSide from the named causal inputs; Sbierski Lemma 3.9 model-free; audit minor (κ = −1 corollaries await the causal inputs, disclosed)
- T-bbs-s6-germ-ext-regular: A3 (Lemma 3.8) at a regular corresponding pair, any analytic (G, X); instance at κ = 0; audit minor (checklist wording fixed by the master; a stronger instance noted)
- T-bbs-s6-cone-slice-regular: B4 at a regular point, both forms, through the static chart; audit clean
- curation: bbsprop:extension2 (partial) gains the three files and two findings in the proof (l.2732, l.2716)
- lean-gx: 213 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it; gate read before statuses and push
- commits: bc9b379c 2572f897 1faec255 2c8f2616 (ledgers last)
- wall time: 21:10–21:55; agents in parallel: 3
- next: T-bbs-s6-spherical-cone (ready); then the planner if fewer than two ready closers (no-corresponding needs the line inputs or can be stated over the interface now)

## 2026-12-04 22:15 · plan (BBS, thirtieth)
- planner: N37 (the translation atlas alone does not carry a germ to a line point; vertex readings and centring suffice plus « a vertex germ is a suspension »); new ready T-bbs-s6-common-sub-enlarge (Thm 3.6's enlargement over named germ and slice hypotheses), T-bbs-s6-corr-type-agree (p singular iff q), T-bbs-vertex-germ-suspension, T-bbs-s6-line-cylinder-chart; spherical-cone ready; no-corresponding narrowed to the interface and Thm 3.13; germ-ext-line re-scoped to the transport; new planned T-bbs-s6-line-germ-model
- no delegated ruling; a doc slip in GermExtRegular fixed
- gates: roadmap ✓, atlas ✓
- next: T-bbs-s6-spherical-cone, T-bbs-s6-common-sub-enlarge, T-bbs-s6-corr-type-agree (lean-gx cap 3)

## 2026-12-04 23:10 · wave of 3 · T-bbs-s6-spherical-cone, T-bbs-s6-corr-type-agree, T-bbs-s6-common-sub-enlarge
- T-bbs-s6-spherical-cone: H_α as a geodesic metric space with the static-domain hypotheses and its Cauchy slice; isometric to AdSHemi 2 at α = 2π; audit clean
- T-bbs-s6-corr-type-agree: at a corresponding pair p is singular iff q is (push-up not needed for the segment); no κ = −1 instance of the iff yet; audit minor (checklist fixed by the master)
- T-bbs-s6-common-sub-enlarge: Thm 3.6's enlargement over germs both ways and a cone slice (no global hyperbolicity); finding in the proof at l.2717–2720 (injectivity); no joint κ = −1 instance yet; audit minor (checklist fixed by the master)
- curation: bbsprop:extension2 (partial) gains two files and a finding
- lean-gx: 216 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it; gate read before statuses and push
- commits: 51a69381 d0681d43 0233384f 4e827045 (ledgers last)
- wall time: 22:15–23:10; agents in parallel: 3
- next: T-bbs-vertex-germ-suspension, T-bbs-s6-line-cylinder-chart (ready), and whatever the spherical cone unblocks

## 2026-12-05 00:20 · wave of 3 · T-bbs-s6-no-corresponding, T-bbs-vertex-germ-suspension, T-bbs-s6-line-cylinder-chart
- T-bbs-s6-no-corresponding: the DEC-283 route assembled over NoCorrInterface (regular fields discharged): Thm 3.13, T2 gluing, bbsprop:extension2 for DEC-279's class over the interface; only the empty space witnessed (not vacuous); audit minor (docstring and a finding's reason fixed by the master). Audit asks: a closer target for (K) on the static domain of ũAdS₃ (a non-empty member), and (K) for every Cauchy surface in T-bbs-s6-cbg-causal-inputs
- T-bbs-vertex-germ-suspension: N37 § 3's unscaled claim refuted (a change of lift rescales the radius); corrected: a vertex germ is a rescaled suspension extending globally; audit clean. DEC-285 (delegated): the scaled form is of record. T-bbs-s6-line-germ-model must use exists_global_iso_of_vertex_germ (and ρ = 1 at the poles)
- T-bbs-s6-line-cylinder-chart: the (T, ρ, φ) chart a whole neighbourhood of the vertex; audit clean
- lean-gx: 219 strict files
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it; gate read before statuses and push
- commits: b8c43104 37c54bb7 4572aa34 4ca5f3a8 (ledgers last)
- wall time: 23:15–00:20; agents in parallel: 3
- next: the planner (line-germ-model re-scoped, line-time, the (K) inputs; no ready closer)

## 2026-12-05 00:40 · plan (BBS, thirty-first)
- planner: N38 (the ProperSpace obstruction does not apply to a static domain: diamonds sit in compact superlevel sets; the every-Cauchy-surface compactness chain; « ρ = 1 at the poles » holds only when Q(p′) = Q(p), not needed: the line lemma suffices); ready T-bbs-s6-line-germ-model (re-scoped to the global rescaled suspension), T-bbs-s6-line-static-homeo (topological half of line-time), T-bbs-cauchy-slabs (model-free), T-bbs-ads-static-domain-causal ((K) without ProperSpace); planned T-bbs-ads-static-domain-member (the first non-empty NoCorrInterface member); line-time narrowed to its causal half; cbg-causal-inputs widened to every Cauchy surface; germ-ext-line and cone-slice-line refined
- no delegated ruling
- gates: roadmap ✓, atlas ✓ (no Lean)
- next: T-bbs-s6-line-germ-model, T-bbs-s6-line-static-homeo, T-bbs-cauchy-slabs (lean-gx cap 3)

## 2026-12-05 01:40 · wave of 3 · T-bbs-cauchy-slabs, T-bbs-s6-line-germ-model, T-bbs-s6-line-static-homeo
- T-bbs-cauchy-slabs: both slabs compact for every Cauchy surface, model-free; NoCorrCausal from per-member inputs; audit clean
- T-bbs-s6-line-germ-model: an isomorphism along a line segment approaching the vertex extends to the vertex; the line lemma (radial factor |c| at the poles); identity principle at singular points; audit minor (a checklist row fixed by the master)
- T-bbs-s6-line-static-homeo: a ball about a line point ≃ₜ a neighbourhood of (0, apex) in ℝ × H_α; period = cone angle, ψ injective; audit minor (the cos θ ≥ 0 clause is removable by shrinking ε₀; optional, left for line-time)
- lean-gx: 222 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it; gate read before statuses and push
- commits: e0c0e487 2381a15a ce3e41ef ef8396f7 (ledgers last)
- wall time: 00:45–01:40; agents in parallel: 3
- next: T-bbs-ads-static-domain-causal (ready); germ-ext-line and line-time now unblocked (planner or direct)

## 2026-12-05 02:50 · wave of 3 · T-bbs-ads-static-domain-causal, T-bbs-s6-germ-ext-line, T-bbs-s6-line-time
- T-bbs-ads-static-domain-causal: static domains globally hyperbolic, Tarentin and push-up without ProperSpace (ũAdS₃, H_α); 0 < f ↔ 0 < g not needed; audit clean
- T-bbs-s6-germ-ext-line: A3 at corresponding pairs of line points; both germ fields of NoCorrInterface under (K); bbsprop:extension2 for DEC-279's class now rests on (K) and the cone slices at line points; audit minor (checklist fixed by the master)
- T-bbs-s6-line-time: partial. The regular half graduated (GX.Lorentz.LineStaticCausal: the static chart a ChartIso at regular points, a local time function; audit minor, docstrings fixed); the whole-ball statement stays in the scaffold (GXScaffold.Lorentz.LineStaticCausalLine) on one tagged sorry exists_isoNear_line (four steps: carry the curve clause, KLe for every chart value, regular pairs near the line, the converse). Status back to planned for the planner to split
- for T-bbs-ads-static-domain-member: the audit lists what the subtype still needs for isCompact_slabs_of_pushUp (instances, CausallyArcConnected, a time function, Z±, NoPastEndpoint, NonemptyChronalCones; a lt/le transfer lemma for restrict.toSubtype)
- lean-gx: 225 strict files (1 new scaffold file, 1 tagged sorry)
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it; gate read before statuses and push
- commits: 41612d48 b53f4ac1 111310f1 9f33dd07 (ledgers last)
- wall time: 01:45–02:50; agents in parallel: 3
- next: the planner (line-time's line-point half, static-domain-member, cone-slice-line, the (K) inputs with singular lines)

## 2026-12-05 03:10 · plan (BBS, thirty-second)
- planner: N39 (curves of record already move between model and structure; the transitions near the line must lie in Γ_p; the cone slice at line points needs exists_isoNear_line, factorised as a named hypothesis; Levin's time function is at the pin, so the member target and (K) reduce to GH ∧ Tarentin ∧ PushUp); ready T-bbs-s6-line-static-devrel, T-bbs-ads-static-domain-member (CauchySlabsLevin, StaticDomainMember), T-bbs-s6-cone-slice-line (over the named ChartIso hypothesis); planned -line-static-forward, -line-static-converse; line-time re-scoped to the assembly; cbg-causal-inputs refreshed (GH at line points the only step without a route)
- no delegated ruling
- gates: roadmap ✓, atlas ✓ (no Lean)
- next: T-bbs-s6-line-static-devrel, T-bbs-ads-static-domain-member, T-bbs-s6-cone-slice-line

## 2026-12-05 04:20 · wave of 3 · T-bbs-s6-line-static-devrel, T-bbs-ads-static-domain-member, T-bbs-s6-cone-slice-line
- T-bbs-s6-line-static-devrel: Γ_p chart changes (every κ), the developed relations at a line point read statically on a window; steps (i)–(ii) of exists_isoNear_line; audit minor (docstring and checklist fixed by the master)
- T-bbs-ads-static-domain-member: (K) from GH, Tarentin, push-up via Levin's time function; the static domain of ũAdS₃ a non-empty member of a class satisfying NoCorrInterface (Thm 3.13 applied, degenerately); finding on N39 § 3; audit minor (helper renamed noIsolatedPoint; NoCorresponding's member notes updated by the master)
- T-bbs-s6-cone-slice-line: cone slices at line points over VertexStaticChartIso, which the scaffold's exists_isoNear_line implies; audit minor (docstring fixed)
- gate: a NEW red before the push (papers-check: two curated StaticDomainMember declarations missing their namespace), fixed in b9321bad before statuses and push
- bbsprop:extension2 for DEC-279's class now rests on (K) for members with singular lines (GH has no route at the pin) and the line-point static chart (forward and converse halves of exists_isoNear_line)
- lean-gx: 229 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines after the fix: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it
- commits: 7606c4a3 3a56a65e dd0e5a1b 2f170746 (ledgers) b9321bad (curation fix)
- wall time: 03:15–04:20; agents in parallel: 3
- next: T-bbs-s6-line-static-forward, T-bbs-s6-line-static-converse (planned on devrel, now done)

## 2026-12-05 05:00 · wave of 2 · T-bbs-s6-line-static-forward, T-bbs-s6-line-static-converse
- T-bbs-s6-line-static-forward: a relation of record near a time-like line gives the static relation (continuous induction); the forward half of E0.IsoNear on lineWin; audit clean
- T-bbs-s6-line-static-converse: a static relation pulls back to a relation of record (one curve); the converse half; audit clean (a probe conjoined the two into exists_isoNear_line's conclusion, under hcos; the assembly should use staticCausality_of_rel_lineWin, whose window is explicit)
- T-bbs-s6-line-time back to ready: the assembly (both halves, hcos from exists_lineStatic_radius' by restricting ε, LineStaticCausalLine to strict, VertexStaticChartIso discharged)
- lean-gx: 231 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it; gate read before statuses and push
- commits: de62495f a6184813 0ec37242 (ledgers last)
- wall time: 04:25–05:00; agents in parallel: 2
- next: T-bbs-s6-line-time (the assembly)

## 2026-12-05 05:40 · wave of 1 · T-bbs-s6-line-time (assembly)
- T-bbs-s6-line-time: exists_isoNear_line closed (forward ∧ converse on lineWin, every point of the ball, hcos derived from |T| < 1); the static chart a ChartIso through the line; VertexStaticChartIso proved, so the cone slices hold at every point of a particle structure and NoCorrInterface's slice field holds for DEC-279's class outright; audit AUDIT-2 minor (stale docstrings in three strict files fixed by the master); the scaffold has no Lorentz module left
- bbsprop:extension2 for DEC-279's class now rests on (K) alone: GH, Tarentin, push-up for members with singular lines (Tarentin at line points now within reach of the static chart; push-up at line points not built; GH no route at the pin)
- a scaffold deletion missed by the target commit was committed separately (237b9a2c), ledgers rebuilt after it (9af0579e)
- lean-gx: 233 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it; gate read before statuses and push
- commits: ba0541f2 3772f07c 237b9a2c 9af0579e and a curation blocker fix
- wall time: 05:05–05:40; agents: 1
- next: the planner ((K) for members with singular lines: Tarentin and push-up at line points through the static chart; the GH route)

## 2026-12-05 06:10 · plan (BBS, thirty-third)
- planner: N40. § 1 Tarentin and push-up are local and cross ChartIsos, so they hold for every Causality of record of a particle structure at κ = −1. § 2 CORRECTION: the field (K) of NoCorrInterface is false on causalExtensionTargets (ũAdS₃ is a member, not globally hyperbolic): the journal entries of the last two waves (« extension2 rests on (K) alone ») overstated the position, and GermExtLine's exists_isIso_of_isMax_of_lineSlice is vacuous as stated; the Cauchy surface of record belongs to the extension, not to the class. § 3 global hyperbolicity needs strong causality (no route anywhere) and lean-causal's Geroch engine (scaffold). § 4 a pin bump of lean-gx's Causal is possible (precedent c1d9a45), not urgent
- delegated ruling DEC-286: DEC-283's marking condition is read on the members with a Cauchy surface (cauchyExtensionTargets); DEC-279's class and the printed statement unchanged
- ready: T-bbs-s6-pushup (ParticleCausalLocal: Tarentin and push-up), T-bbs-s6-k-cauchy-class (CauchyClass: the refutation on ũAdS₃, the Cauchy class, extension2 from (K) on it), T-bbs-s6-gh-local-inputs (ParticleGHLocal); planned T-bbs-s6-cauchy-strongly-causal (planner), T-gx-causal-pin-bump-geroch (master); needs-ruling T-ett-geroch-engine-strict (lean-causal, the ETT loop's package: a question for the author)
- curation: extension2's blocker rewritten accordingly
- gates: roadmap ✓, registers ✓, atlas ✓ (no Lean)
- next: T-bbs-s6-pushup, T-bbs-s6-k-cauchy-class, T-bbs-s6-gh-local-inputs

## 2026-12-05 07:10 · wave of 3 · T-bbs-s6-pushup, T-bbs-s6-gh-local-inputs, T-bbs-s6-k-cauchy-class
- T-bbs-s6-pushup: Tarentin and push-up for every Causality of record of a particle structure at κ = −1 (local, through the static charts); (K) reduces to global hyperbolicity on T2 second countable members; audit clean
- T-bbs-s6-gh-local-inputs: local compactness, metrizability, local causal closedness (the Geroch engine's local inputs, unfolded verbatim); audit minor (a static-chart lemma duplicated with ParticleCausalLocal, and no global LocallyCompactSpace instance for AdSHemi 2: left for a cleanup target)
- T-bbs-s6-k-cauchy-class: (K) refuted on DEC-279's class (ũAdS₃, universe 0); cauchyExtensionTargets (DEC-286) with the transfer of extensions and maximality; bbsprop:extension2 for DEC-279's class from (K) on the Cauchy class alone; audit minor (docstrings fixed by the master); the not_ declarations refute a library interface and are not curated under any label
- bbsprop:extension2 now rests on global hyperbolicity of the Cauchy class's members: strong causality (no route) and lean-causal's Geroch engine (scaffold; T-ett-geroch-engine-strict awaits the author)
- lean-gx: 236 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it; gate read before statuses and push
- commits: 02f638ff c7c55983 8a050296 159ed3c7 (ledgers last)
- wall time: 06:15–07:10; agents in parallel: 3
- next: the planner (strong causality of a Cauchy-class member, T-bbs-s6-cauchy-strongly-causal, owner planner)

## 2026-12-05 07:40 · plan (BBS, thirty-fourth)
- planner: N41, a route to strong causality for members of the Cauchy class without limit curves: escape at a fixed scale (§ 2), propagation by Tarentin (§ 3), none on the surface (§ 4), off the surface through the engine's chain with a predicate (§ 5), good local opens at every particle point (§ 6); GH without the engine re-examined and not proposed (§ 7)
- ready: T-bbs-sc-escape (StrongCausalEscape), T-bbs-sc-cauchy-step (CauchyStrongStep), T-bbs-s6-particle-local-sc (ParticleLocalSC), T-gx-particle-chart-dedup (exclusive cleanup: one static-chart lemma, a global AdSHemi instance); planned T-bbs-s6-cauchy-sc-assembly (needs the strict engine and the pin bump)
- question for the author, with T-ett-geroch-engine-strict: should the engine's graduation include the predicate form of exists_antitone_chain, and the model-free strong-causality theorem live in lean-causal?
- no delegated ruling
- gates: roadmap ✓, atlas ✓ (no Lean)
- next: T-bbs-sc-escape, T-bbs-sc-cauchy-step, T-bbs-s6-particle-local-sc

## 2026-12-05 08:50 · wave of 3 · T-bbs-s6-particle-local-sc, T-bbs-sc-escape, T-bbs-sc-cauchy-step
- T-bbs-s6-particle-local-sc: good open sets at every point of a particle structure (locally strongly causal); audit clean
- T-bbs-sc-escape: the local criterion and the escape lemma, model-free (N closed or M Hausdorff; the form with neither left open); audit minor (three « verbatim » claims reworded by the master)
- T-bbs-sc-cauchy-step: propagation of a failure of strong causality, none on the Cauchy surface, the step clause; audit AUDIT-1 major (GX.CauchyStrongStep.totalLine clashed with Causal.totalLine), one fix round (Causal.totalLine used), AUDIT-2 clean
- the strong-causality assembly (T-bbs-s6-cauchy-sc-assembly) and global hyperbolicity wait on the Geroch engine's graduation in lean-causal (T-ett-geroch-engine-strict, the author's question) and lean-gx's pin bump
- lean-gx: 239 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it; gate read before statuses and push
- commits: 84ad2010 42a2bb2a 6c751597 6d8208fb (ledgers last)
- wall time: 07:45–08:50; agents in parallel: 3
- next: T-gx-particle-chart-dedup (exclusive cleanup); then the BBS frontier waits on the author's answer about the Geroch engine

## 2026-12-05 09:20 · wave of 1 · T-gx-particle-chart-dedup (exclusive cleanup)
- T-gx-particle-chart-dedup: the duplicated static-chart lemma removed (ParticleCausalLocal reads exists_staticChartIso), AdSHemi's local compactness a global instance; lake build GX green; audit minor (a checklist row and kb 0711 reworded by the master)
- lean-gx: 239 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it
- commits: 806d6e8c 988768d8
- next: the planner; the strong-causality assembly and global hyperbolicity wait on the author's answer about the Geroch engine (T-ett-geroch-engine-strict)

## 2026-12-05 09:50 · plan (BBS, thirty-fifth)
- planner: N42. Only the global theorems over the Cauchy class wait on the Geroch engine; one explicit domain or a local statement does not. A GH particle structure with a singular line from the static chart (a small static diamond's preimage in e(𝔢(L))); the closure lemma's edgelessness by the paper's graph argument read in the static chart (θ < 2π unused); not in reach: static-maximal, stable, cauchy (general), the wedge charts (space-like lines), the general vertex germ
- ready: T-bbs-s6-gh-particle-domain (StaticParticleDomain), T-bbs-s6-closure-graph (StaticGraph, model-free), T-bbs-s6-particle-static-curves (ParticleStaticCurves); planned T-bbs-s6-gh-particle-record (StaticParticleCauchy), the closure lemma routed (ClosureEdgeless)
- delegated ruling DEC-287: bbslem:closure_closed_edgeless_achronal of record for every particle structure (every cone angle), the massive form a corollary; « closed edgeless subset of M* » as in DEC-267 (c)
- gates: roadmap ✓, registers ✓, atlas ✓ (no Lean)
- next: the three ready targets

## 2026-12-05 10:55 · wave of 3 · T-bbs-s6-particle-static-curves, T-bbs-s6-closure-graph, T-bbs-s6-gh-particle-domain
- T-bbs-s6-particle-static-curves: the static chart at every singular point of a particle structure, curves of record both ways; audit clean
- T-bbs-s6-closure-graph: the model-free graph lemma (the closure is a separating 1-Lipschitz graph near a point; connectedness necessary), chronological convexity of static domains; audit clean
- T-bbs-s6-gh-particle-domain: a globally hyperbolic particle structure with a singular line (a static diamond's preimage in e(𝔢(L))), the first instances with a singular point of LineInextensible (iv) and GerochLines (i)–(iii); audit minor (two docstring words fixed by the master; the vertex in M_c stated in prose only; sphDiamond overlaps StaticGraph's staticDiamond: a later cleanup)
- lean-gx: 242 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it; gate read before statuses and push
- commits: f46a4a85 28a3ec01 08f85001 66c9433f (ledgers last)
- wall time: 09:55–10:55; agents in parallel: 3
- next: T-bbs-s6-gh-particle-record and T-bbs-s6-closure-lemma (dependencies now done), or the planner

## 2026-12-05 12:00 · wave of 2 · T-bbs-s6-gh-particle-record, T-bbs-s6-closure-lemma
- T-bbs-s6-gh-particle-record: the slice of the static diamond domain a Cauchy surface of record; the first member of the Cauchy class with a singular point (the vertex on the slice); audit clean
- T-bbs-s6-closure-lemma: bbslem:closure_closed_edgeless_achronal closed 1/1, MARKED (DEC-287, DEC-267 (c)), for every particle structure (the massive form a corollary); two findings in the proof (the wedge and θ < 2π unused; the local achronality unused); audit clean, mark supported
- lean-gx: 244 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it; gate read before statuses and push
- commits: d3d3949e 7457d50f ccd33b3f (ledgers last)
- wall time: 11:00–12:00; agents in parallel: 2
- next: the planner (the BBS frontier outside the Geroch engine: § 6.3–6.4 at the static domain, cleanups; the engine question stays with the author)

## 2026-12-05 12:30 · plan (BBS, thirty-sixth)
- planner: N43. § 6.3's « if » half stays out of reach through the static chart (class membership of g″, uniform cone opening); admissible measures for particle structures from strict lean-causal pieces (the engine-free input of Geroch (i)⇒(ii)); correction to N42 § 5: Levin gives a time function, not a Cauchy time function; hreg at every singular point; splitting and the smoothing remark stay global
- ready: T-bbs-s6-particle-measures (ParticleMeasures), T-bbs-s6-particle-cauchy-local (ParticleCauchyLocal, a clause added to ParticleStaticCurves), T-gx-static-diamond-dedup (StaticParticleDomain); planned T-bbs-s6-ghtime-geroch, T-bbs-s6-cauchy-local-regular; needs-ruling T-bbs-s6-ghtime (a question for the author: bbsprop:ghtime with levels lean-causal Cauchy surfaces, a weaker form than printed)
- curation: the blockers of bbsprop:ghtime and bbscor:splitting
- the dedup edits StaticParticleDomain, which particle-cauchy-local uses: run in a separate wave (it is the master's call)
- no delegated ruling
- gates: roadmap ✓, atlas ✓ (no Lean)
- next: T-bbs-s6-particle-measures, T-bbs-s6-particle-cauchy-local

## 2026-12-05 13:40 · wave of 2 · T-bbs-s6-particle-cauchy-local, T-bbs-s6-particle-measures
- T-bbs-s6-particle-cauchy-local: every singular point of every particle structure has arbitrarily small connected neighbourhoods in the Cauchy class with the point on a Cauchy surface of record (no T2 or countability on M); hreg at every singular point; audit minor
- T-bbs-s6-particle-measures: measures admissible in the past and in the future for T2, second countable, strongly causal particle structures (the engine-free input of Geroch (i)⇒(ii)); audit minor
- duplications to fold in T-gx-static-diamond-dedup: exists_particleStaticChart_reg vs the strict exists_particleStaticChart (fold clause (vii) in); exists_separableStaticChartIso vs exists_staticChartIso (add the separability clause); SphHemiCone σ-compactness proved twice (instSigmaCompactSpace, sigmaCompactSpace); the redundant T2/second-countable section variables of StaticParticleDomain/StaticParticleCauchy
- lean-gx: 246 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it; gate read before statuses and push
- commits: f097910d 53cdc378 68783f50 (ledgers last)
- wall time: 12:35–13:40; agents in parallel: 2
- next: T-gx-static-diamond-dedup (widened, exclusive), then the planner

## 2026-12-05 14:30 · wave of 1 · T-gx-static-diamond-dedup (widened cleanup)
- T-gx-static-diamond-dedup: one static diamond (sphDiamond = staticDiamond), the regular-chart clause folded into the strict exists_particleStaticChart, one separable chart construction, one σ-compactness instance for SphHemiCone, redundant T2/second-countable hypotheses dropped (three theorems strengthened); no statement weakened; lake build GX green; audit minor (two stale SCOPE lines and kb 0744 fixed by the master)
- lean-gx: 246 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it
- commits: b9ba7374 517d04e9
- next: the planner (remaining engine-free BBS work); open author questions: the Geroch engine's graduation (T-ett-geroch-engine-strict), bbsprop:ghtime's levels (T-bbs-s6-ghtime), OQ-175

## 2026-12-05 15:40 · wave of 2 · T-bbs-s6-ghtime-geroch, T-bbs-s6-cauchy-local-regular
- T-bbs-s6-ghtime-geroch: Geroch (i)⇒(ii) at T2 second countable particle structures: lean-causal GH gives a Cauchy time function whose levels are lean-causal Cauchy surfaces; bbsprop:ghtime not marked (the author's question on its levels, T-bbs-s6-ghtime); audit clean
- T-bbs-s6-cauchy-local-regular: Cauchy-class neighbourhoods at regular points too; every point of a particle structure has a neighbourhood basis in the Cauchy class (local global hyperbolicity of record); audit minor (its general static-chart diamond lemmas duplicate StaticParticleDomain/StaticParticleCauchy: a cleanup)
- lean-gx: 248 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it; gate read before statuses and push
- commits: 6811fae9 97130390 74ee17da (ledgers last) and 49b1e90d (a blocker re-pointed after a refused status)
- wall time: 14:35–15:40; agents in parallel: 2
- next: the planner; the remaining BBS global results wait on the author (Geroch engine, ghtime's levels, OQ-175)

## 2026-12-05 16:00 · plan (BBS, thirty-seventh)
- planner: N44. § 1 the diamond-lemma cleanup and its trap (c = π/2: compactness in the superlevel form); § 2 the § 6.4 definitions are marked but had no κ = −1 instance with a particle (curation); § 3 § 7's first lemma needs no engine: M(S) is conformally the static spacetime ℝ × S, with an explicit chart onto the static cone domain at the cone point (a route: hyperbolic cone, Fuchsian chart, Fuchsian spacetime); § 4 the surgery and the non-uniqueness remark stay out of reach; § 5 the other candidates unchanged
- ready: T-gx-chart-diamond-dedup (exclusive cleanup), T-bbs-s6-gh-record-instances (master, curation), T-bbs-s7-hyp-cone (HypPlaneCone); planned T-bbs-s7-fuchsian-chart, T-bbs-s7-fuchsian-spacetime (bbslem:spacetime_particle_corresponding_singular)
- no delegated ruling yet (three readings proposed for the Fuchsian spacetime, to be ruled when it is dispatched)
- gates: roadmap ✓, atlas ✓ (no Lean)
- next: T-gx-chart-diamond-dedup (alone in lean-gx), T-bbs-s6-gh-record-instances by the master; then T-bbs-s7-hyp-cone

## 2026-12-05 16:50 · wave of 1 · T-gx-chart-diamond-dedup (+ T-bbs-s6-gh-record-instances by the master)
- T-bbs-s6-gh-record-instances (master): the § 6.4 definitions curated with their first κ = −1 instance with a particle (87f1269e)
- T-gx-chart-diamond-dedup: the general static-chart diamond lemmas in StaticParticleDomain/StaticParticleCauchy, the H_α lemmas their instances (compactness of superlevel sets, so c = π/2 stays); no statement weakened; lake build GX green; audit clean
- lean-gx: 248 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it; gate read before statuses and push
- commits: 87f1269e 4175063c ab95f1df
- next: T-bbs-s7-hyp-cone (§ 7's route, N44 § 3)

## 2026-12-05 17:30 · wave of 1 · T-bbs-s7-hyp-cone
- T-bbs-s7-hyp-cone: the hyperbolic cone of angle α (HypPlaneCone), a proper geodesic metric space, its static spacetime globally hyperbolic, isometric to ℍ at 2π; audit clean
- lean-gx: 249 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it
- commits: 416f97fa 84eadf7a
- next: T-bbs-s7-fuchsian-chart (its dependency now done)

## 2026-12-05 18:40 · wave of 1 · T-bbs-s7-fuchsian-chart
- T-bbs-s7-fuchsian-chart: the Fuchsian chart, a homeomorphism and causal isomorphism from ℝ × HypPlaneCone α onto the static domain over SphHemiCone α (an exact identity between the two laws of cosines); a model-free lemma: a chart of static spacetimes carrying the global relations is a ChartIso; at 2π the paper's F onto adsStaticDomain; audit minor (a « domain of dependence » wording reworded by the master)
- lean-gx: 250 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it
- commits: 170344c0 0005f185
- next: T-bbs-s7-fuchsian-spacetime (bbslem:spacetime_particle_corresponding_singular): it needs a NOTES route for the hyperbolic cone-surface layer and the chart overlaps (planner), and the three readings of N44 to be ruled

## 2026-12-05 19:10 · plan (BBS, thirty-eighth, § 7)
- planner: N45, the route of bbslem:spacetime_particle_corresponding_singular: cone surfaces of record by an atlas into the plane S_n = n^⊥ ∩ AdS₃ with cone charts onto HypPlaneCone (the metric a separate datum); M(S) = ℝ × S through the normal evolution F (linear overlaps) and, at cone points, through the Fuchsian chart and the line static chart; its causality the static causality of ℝ × S; levels Cauchy surfaces of record when S is complete; no cheap closed cone surface
- ready: T-bbs-elliptic-every-angle (EllipticAngle: circles of every cone angle), T-bbs-s7-cone-surface (HypConeSurface); planned -fuchsian-kstructure, -fuchsian-particle, -fuchsian-causality, -fuchsian-levels, and the label assembly -fuchsian-spacetime
- delegated rulings: DEC-288 (the three readings of N44 § 3), DEC-289 (« complete » as CompleteSpace plus GeodesicSpace, Hopf–Rinow–Cohn-Vossen a named cited input); T-bbs-s7-fuchsian-spacetime needs-ruling → planned
- gates: roadmap ✓, registers ✓, atlas ✓ (no Lean)
- next: T-bbs-elliptic-every-angle, T-bbs-s7-cone-surface

## 2026-12-05 20:30 · wave of 2 · T-bbs-elliptic-every-angle, T-bbs-s7-cone-surface
- T-bbs-elliptic-every-angle: Γ_p at a time-like point contains every rotation; circles of every cone angle θ > 0; e(𝔢(L)) a particle structure of angle θ at every κ, massive iff θ < 2π; kb 0344 superseded; audit clean
- T-bbs-s7-cone-surface: hyperbolic cone surfaces of record (HypConeStructure: atlas into S_n = n^⊥ ∩ AdS₃, cone charts onto HypPlaneCone α, a compatible metric IsConeMetric separately); instances one cone point and S_n; audit minor (two-sheet caveat and a checklist word fixed by the master)
- lean-gx: 252 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it; gate read before statuses and push
- commits: 77a65f1f 7bfec85f f09e5b01 (ledgers last)
- wall time: 19:10–20:30; agents in parallel: 2
- next: T-bbs-s7-fuchsian-kstructure (its dependency now done)

## 2026-12-05 21:20 · wave of 1 · T-bbs-s7-fuchsian-kstructure
- T-bbs-s7-fuchsian-kstructure: the normal evolution F a homeomorphism onto {|P_t| < 1} ⊆ AdS₃ commuting with G_n; M(S) a singular κ = −1 structure on ℝ × S for every singular (G_n, S_n)-structure; at 2π isomorphic off the apex line to an open set of ũAdS₃; audit clean (one title wording adjusted by the master)
- lean-gx: 253 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it
- commits: 0e834283 313b2698
- next: T-bbs-s7-fuchsian-particle (its dependencies now done)

## 2026-12-05 22:10 · wave of 1 · T-bbs-s7-fuchsian-particle
- T-bbs-s7-fuchsian-particle: M(S) a particle structure for every hyperbolic cone structure, the cone angle of each line the printed one (well defined), a singular AdS spacetime iff S is Hausdorff, massive iff every cone angle < 2π; audit minor (a heading and a docstring fixed by the master; the auditor recommends keeping T2 off HypConeStructure, as on chart structures)
- lean-gx: 254 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it
- commits: e8731ef3 2a362dd6
- next: T-bbs-s7-fuchsian-causality (its dependency now done)

## 2026-12-05 23:00 · wave of 1 · T-bbs-s7-fuchsian-causality
- T-bbs-s7-fuchsian-causality: every Causality of record of M(S) is the static causality of ℝ × S under IsUpper (charts into the upper sheet), globally hyperbolic for S proper; on the lower sheet M(S) is time-reversed (a Lean counterexample, a fault of the hub's definition of cone surfaces, not of the paper); audit clean
- DEC-290 (delegated, definitional): hyperbolic cone surfaces of record are time-oriented (upper-sheet charts); the field is to be added to HypConeSurface (a cleanup target via the planner), IsUpper a hypothesis meanwhile
- lean-gx: 255 strict files
- gates: lean-gx ✓, roadmap ✓, registers ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it
- commits: cc7ad851 35c54bfa
- next: the planner (the upper field in HypConeSurface, then T-bbs-s7-fuchsian-levels)

## 2026-12-05 23:20 · plan (BBS, thirty-ninth, § 7)
- planner: N46 (G_n keeps each sheet of S_n; the upper field costs no generality: near cone points charts are upper, and a lower structure with no cone point is the flip of an upper one; a field rather than a restricted model). Ready T-bbs-s7-cone-upper (exclusive: HypConeStructure = UnorientedHypConeStructure + upper, IsUpper a theorem, the causality results drop IsUpper; edits HypConeSurface, FuchsianStructure, FuchsianParticle, FuchsianCausality). T-bbs-s7-fuchsian-levels and -spacetime refined (levels on DEC-289's hypotheses, no ProperSpace)
- no delegated ruling
- gates: roadmap ✓, atlas ✓ (no Lean)
- next: T-bbs-s7-cone-upper (alone in lean-gx)

## 2026-12-05 23:59 · wave of 1 · T-bbs-s7-cone-upper (exclusive)
- T-bbs-s7-cone-upper: HypConeStructure = UnorientedHypConeStructure + the upper field (DEC-290); IsUpper a theorem; the causality of M(S) is static and GH (S proper) with no extra hypothesis; a record instance on S_n; lower-plane counterexample unchanged on the unoriented layer; no weakening; lake build GX green; audit minor (kb names and a header fixed by the master)
- lean-gx: 255 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it
- commits: 18459051 ac1dcfb1
- next: T-bbs-s7-fuchsian-levels (its dependencies now done)

## 2026-12-06 00:30 · wave of 1 · T-bbs-s7-fuchsian-levels
- T-bbs-s7-fuchsian-levels: every level of M(S) is a space-like Cauchy surface of record for every Causality of record (S complete geodesic, DEC-289, no ProperSpace); M(S) globally hyperbolic in the BBS sense; at a cone point the level is the rotation-invariant graph τ = arctan(sinh s / cosh r) (DEC-288 (c)); audit minor (a SCOPE sentence added by the master)
- for the assembly (audit): Cauchy-class membership of M(S) to state; Hopf–Rinow–Cohn-Vossen to name as DEC-289's cited input; the t-levels are the s-levels (DEC-288 (b))
- lean-gx: 256 strict files
- gates: lean-gx ✓, roadmap ✓, atlas ✓; hub FAIL lines: only the known papers/bbs restate (/restate's) and test_no_model_in_gates which reruns it
- commits: e847699a 8dda34da
- next: T-bbs-s7-fuchsian-spacetime, the assembly of bbslem:spacetime_particle_corresponding_singular

## 2026-12-05 · wave of 1 · T-bbs-s7-fuchsian-spacetime
- T-bbs-s7-fuchsian-spacetime: closed 1/1 labels; bbslem:spacetime_particle_corresponding_singular MARKED (DEC-284, DEC-288, DEC-289, DEC-290); audit minor (two docstring wordings, fixed before graduation)
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red (/restate's) and test_no_model_in_gates, which reruns it
- commits: feeb7091 34074245
- next: no BBS closer ready; plan (§ 7 surgery near a singular line point, static-maximal, what remains outside the Geroch engine)

## 2026-12-06 · plan (BBS, fortieth, § 7 surgery)
- planner: N47. The cylindrical neighbourhoods of M(S) start the § 7 surgery. The printed « open retract M′ with boundary S₋ ∪ S₊ » cannot hold in a Hausdorff space (the range of a retraction is closed); the proposed form is the open slab with its closure a retract (a ruling is needed only before T-bbs-s7-cylindrical marks). Ready: T-bbs-s7-cone-ball (HypPlaneCone α ≃ₜ ℂ), T-bbs-s7-static-cylinder. Planned: T-bbs-s7-regular-ball, T-bbs-s7-cylindrical, T-bbs-s7-surgery-key (waits on T-3p1-theta-graduate, the author's)
- gates: roadmap ✓ (no Lean)
- next: wave of T-bbs-s7-cone-ball and T-bbs-s7-static-cylinder

## 2026-12-06 · wave of 2 · T-bbs-s7-cone-ball, T-bbs-s7-static-cylinder
- T-bbs-s7-cone-ball: research closed (HypPlaneCone α ≃ₜ ℂ; small balls about a cone point are discs); audit clean
- T-bbs-s7-static-cylinder: research closed (static cylinders of M(S) with the causal clauses of l.3024–3027; the printed « open retract » of l.3038 refuted, form of record DEC-291, delegated, proved); audit minor, fixed before graduation. bbsdef:singular_spacetime_homeomorphic_neighborhood and bbsrem:itemize_spacelike_slice_through curated partial, blocked on T-bbs-s7-cylindrical; the refutation is added to T-restate-held-curation (/restate holds papers/bbs)
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: 8f96281b a100b2bc 82a1acf8
- next: no BBS closer ready; plan (T-bbs-s7-regular-ball now unblocked, then T-bbs-s7-cylindrical)

## 2026-12-06 · wave of 2 · T-bbs-s7-regular-ball, T-bbs-s7-cylindrical
- T-bbs-s7-regular-ball: research closed (small balls about every point of a cone surface of record are discs; G_n transitive on the upper sheet); audit clean
- T-bbs-s7-cylindrical: bbsdef:singular_spacetime_homeomorphic_neighborhood MARKED (IsCylindrical, a definition of record under DEC-213); bbsrem:itemize_spacelike_slice_through partial: both bullets proved in M(S) (the second in DEC-291's form), but the every-point first bullet is a one-line composition with HypConeBallRegular not yet written as a declaration; audit minor (SCOPE completed)
- the regular-ball file was written as scaffold CylindricalRegular.lean through a slip in the master's dispatch, and graduated as GX/Lorentz/HypConeBallRegular.lean
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: 11e7fa71 209e111f 0e951c84
- next: plan (the one-line every-point assembly marking the remark; then the § 7 surgery beyond surgery_key, which waits on T-3p1-theta-graduate)

## 2026-12-06 · plan (BBS, forty-first, § 7)
- planner: N48. The statement of record of bbsrem:itemize_spacelike_slice_through is the general form (DEC-292, delegated); its M(S) form is an instance. The general route needs local cylinders in the static charts and global push-offs of a Cauchy slice (§ 6.4, behind T-bbs-s6-ghtime). Ready: T-bbs-s7-itemize-every (M(S) at every point, the slices Cauchy when S is complete) and T-bbs-s7-sph-cone-ball (SphHemiCone α ≃ₜ ℂ). Planned: T-bbs-s7-local-cylinder, T-bbs-s7-cylindrical-general, T-bbs-s7-surgery-cor, T-bbs-s7-pp
- gates: roadmap ✓, registers ✓ (no Lean)
- next: wave of T-bbs-s7-itemize-every and T-bbs-s7-sph-cone-ball

## 2026-12-06 · wave of 2 · T-bbs-s7-itemize-every, T-bbs-s7-sph-cone-ball
- T-bbs-s7-itemize-every: closed. bbsrem:itemize_spacelike_slice_through holds in M(S) at every point, with Cauchy slices when S is complete. The row stays partial under DEC-292 (the general form is the statement of record). Audit clean
- T-bbs-s7-sph-cone-ball: research closed (SphHemiCone α ≃ₜ ℂ; balls about the apex and about the AdSHemi pole are discs). Audit minor: its short names repeat HypPlaneCone's (kb 0807)
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: 8056661d 7b14862d 97d26060
- next: T-bbs-s7-local-cylinder (its dependency is done); the general form then waits on § 6.4's push-offs (T-bbs-s6-ghtime, the author's)

## 2026-12-06 · wave of 1 · T-bbs-s7-local-cylinder
- T-bbs-s7-local-cylinder: research closed. Local cylinders exist at every point of a particle structure at κ = −1: one static chart source and one δ₀ for every Causality of record, caps relative to the chart being discs, forming a fundamental family. Route change at regular points: AdSHemi balls are discs by the convex-body homeomorphism, so no recentring is needed. Audit minor (two helpers in a narrow namespace, kb 0810). Made ready by the master: its dependency was done and the planner's block was complete
- bbsrem:itemize_spacelike_slice_through stays partial. Its blocker now points at T-bbs-s7-cylindrical-general, whose global half waits on § 6.4's push-offs (T-bbs-s6-ghtime, the author's)
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: 05edd666 1f57c9b0
- next: plan. Every remaining § 7 target waits on T-3p1-theta-graduate or T-bbs-s6-ghtime; look elsewhere in BBS

## 2026-12-06 · plan (BBS, forty-second)
- planner: N49. Every remaining § 7 target waits on T-3p1-theta-graduate or T-bbs-s6-ghtime. Ready: T-bbs-hyp-triangle (hyperbolic triangles of every angle sum < π, given by their chart data, toward the double D(T), § 7's first closed instance with three particles) and T-bbs-ds-isotropic-apex-dirs (the isotropic directions at a space-like singular point of degree 2k: 2k of them, k future and k past). Planned: T-bbs-hyp-triangle-double, T-bbs-big-bang-sphere. T-bbs-ds-isotropic-spacelike refined
- gates: roadmap ✓ (no Lean)
- next: wave of T-bbs-hyp-triangle and T-bbs-ds-isotropic-apex-dirs

## 2026-12-06 · wave of 2 · T-bbs-hyp-triangle, T-bbs-ds-isotropic-apex-dirs
- T-bbs-hyp-triangle: research closed. Hyperbolic triangles of record exist iff αᵢ > 0 and Σαᵢ < π (necessity by Gram determinants); lorentz 2 →* G_n; vertex rotations in G_n. bbsrem:easy_construct_singular_hyperbolic curated partial, blocked on T-bbs-hyp-triangle-double. Audit minor (one lemma renamed; general lemmas noted in kb 0817)
- T-bbs-ds-isotropic-apex-dirs: research closed. On the link at degree 2k there are 2k isotropic points per label, k future and k past. A planner claim about arcs holds only for the normalised lift; its counterexample and true forms are proved (no printed statement involved). Audit minor (docstring qualifier)
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: 77f8a6ab 73b6f568 e320e45c
- next: T-bbs-hyp-triangle-double (its dependency is done)

## 2026-12-06 · wave of 1 · T-bbs-hyp-triangle-double
- T-bbs-hyp-triangle-double: closed. The double of every hyperbolic triangle is a HypConeStructure of record on a compact space ≃ₜ 𝕊², with three cone points of angles 2αᵢ. M(D(t)) is a singular AdS spacetime with three massive particles: § 7's first closed instance, and its first with more than one particle. bbsrem:easy_construct_singular_hyperbolic stays partial, blocked on T-bbs-big-bang-sphere (and its second sentence has no route). Audit minor (duplicate Fact instance dropped at graduation)
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: 74797c39 04951a6f
- next: plan (T-bbs-big-bang-sphere is planner-owned; the cone metric of the double would give compact Cauchy slices)

## 2026-12-06 · plan (BBS, forty-third)
- planner: N50. Ready:
  - T-bbs-hyp-double-dist: the explicit distance of the double, complete, proper and geodesic;
  - T-bbs-hyp-cone-hs: cone surfaces as singular HS-surfaces at regular points, G_n ≃* SO₀(1,2), the regular half of T-bbs-big-bang-sphere;
  - T-bbs-ds-isotropic-apex-leaf: item (ii) of T-bbs-ds-isotropic-spacelike.
- Planned: T-bbs-hyp-double-cone-metric (IsConeMetric for the double, then compact Cauchy slices and GH of M(D(t))) and T-bbs-hyp-cone-hs-apex
- gates: roadmap ✓ (no Lean)
- next: wave of the three

## 2026-12-06 · wave of 3 · T-bbs-hyp-double-dist, T-bbs-hyp-cone-hs, T-bbs-ds-isotropic-apex-leaf
- T-bbs-hyp-double-dist: closed. The double carries a complete, proper, geodesic distance with its topology of record. Audit clean
- T-bbs-hyp-cone-hs: closed. G_n ≃* SO₀(1,2); cone structures become singular HS-structures; the double is a Big Bang at regular points (no de Sitter region; ℍ²₊ in every chart). bbsrem:easy_construct_singular_hyperbolic stays partial. Audit minor (kb 0830)
- T-bbs-ds-isotropic-apex-leaf: closed. The apex class is the apex plus 2k leaves; the planner's c > 0 slip is fixed by c ≠ 0. Audit minor
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: 754ef44e c67437aa 7c3ca31a 8248b909
- next: T-bbs-hyp-double-cone-metric and T-bbs-hyp-cone-hs-apex (their dependencies are done)

## 2026-12-06 · wave of 2 · T-bbs-hyp-double-cone-metric, T-bbs-hyp-cone-hs-apex
- T-bbs-hyp-double-cone-metric: closed. The double's distance is a cone metric of record. M(D(t)) is globally hyperbolic and in the Cauchy class, every level is a compact Cauchy surface ≃ 𝕊², and every point has a basis of cylindrical neighbourhoods: § 7's first compact instance. Audit clean
- T-bbs-hyp-cone-hs-apex: closed. Cone points are apices of 𝔢(ℝ/θℤ), and every hyperbolic cone structure on a T2 space is a causal singular HS-surface. The double is a Big Bang, causal and positive. Audit minor (one not_ helper renamed; DEC-250 (b) cited)
- T-bbs-big-bang-sphere: done as an umbrella. The first sentence of bbsrem:easy_construct_singular_hyperbolic is proved; only its second sentence (no route) remains
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: a56d7053 a389fa74 cb43290d
- next: no closer is ready; plan

## 2026-12-06 · plan (BBS, forty-fourth)
- planner: N51. Neither implication of bbsthm:thierry is closer-sized: both need the orbit package and length minimisation. Its cases can be realised, though, and the first need is a region vocabulary for singular HS-surfaces.
- Ready:
  - T-bbs-btz-hs-sphere: BTZ-like circles of both orientations exist; their suspensions are causal, positive HS-spheres.
  - T-bbs-hs-regions: hyperbolic, de Sitter and photon parts of a singular HS-surface, chart-independent, a partition.
- Planned: T-bbs-thierry-cases, T-bbs-thierry-realised, T-bbs-wbh-kite (a route for the white hole–black hole sentence: a de Sitter quadrilateral with two BTZ-like points and a tachyon), T-bbs-apex-degree-zero
- Readings under DEC-213 are disclosed. Case (2) is read with the proof's « at least one de Sitter region » (l.2219); that reading is ruled when the cases target lands
- gates: roadmap ✓ (no Lean)
- next: wave of the two

## 2026-12-06 · wave of 2 · T-bbs-btz-hs-sphere, T-bbs-hs-regions
- T-bbs-btz-hs-sphere: closed. BTZ-like circles of both orientations exist, and their suspensions are causal positive HS-spheres. Audit clean
- T-bbs-hs-regions: closed. The hyperbolic, de Sitter and photon parts of every singular HS-structure form a chart-independent partition; the parts are open, and the regions are their connected components. Audit minor (checklist row)
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: 03c7f3be fd843968 5c88f710
- next: T-bbs-thierry-cases (its dependency is done); then T-bbs-thierry-realised

## 2026-12-06 · wave of 1 · T-bbs-thierry-cases
- DEC-293 (delegated): the reading of record of bbsthm:thierry's cases. Case (2) takes its proof's « at least one de Sitter region », under which the cases are exclusive
- T-bbs-thierry-cases: closed. The four cases are predicates over the HSRegions regions and are pairwise exclusive for every singular HS-structure; HS² is in case (1). The printed case (2) holds vacuously of case (3). New OQ-176: case (4) at least one vs exactly one of each, to decide before a classification is stated. Audit minor (a not_ helper renamed)
- gates: lean-gx ✓, roadmap ✓, registers ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: 28dad826 a9956a28 f5b85ac6
- next: T-bbs-thierry-realised (its dependencies are done)

## 2026-12-06 · wave of 1 · T-bbs-thierry-realised
- T-bbs-thierry-realised: closed. The double of every hyperbolic triangle is in case (3) as a Big Bang. The BTZ-like HS-sphere of every BTZ-like circle is in case (2): two de Sitter discs, each with one BTZ-like point, and one hyperbolic region. Cases (1), (2) and (3) now each have an example; case (4) is T-bbs-wbh-kite (planner). Audit clean
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: a21dfc63 fb72d93d
- next: plan (T-bbs-wbh-kite and T-bbs-apex-degree-zero are planner-owned)

## 2026-12-06 · plan (BBS, forty-fifth)
- planner: N52. The white hole–black hole quadrilateral is the double of a de Sitter triangle, with exact rational data. It splits into T-bbs-wbh-data (ready), then -double, -circles, -apex and -realised. The case (4) realisation needs only « at least one of each » and does not wait on OQ-176
- Ready:
  - T-bbs-apex-degree-zero-holonomy: two degree-0 links at one point are both space-like or both light-like;
  - T-bbs-cusp-extreme-types: cuspidal and extreme BTZ-like types occur;
  - T-bbs-thierry-crunch: the Big Crunch side of case (3). It waits for the next wave: at most 3 per package
- To watch: the tachyon's sign (positive only as IsPositiveGlue, DEC-250 (b)); a possible slip at l.1235 is recorded only as an observation
- gates: roadmap ✓ (no Lean)
- next: wave of T-bbs-wbh-data, T-bbs-apex-degree-zero-holonomy, T-bbs-cusp-extreme-types

## 2026-12-06 · wave of 3 · T-bbs-cusp-extreme-types, T-bbs-apex-degree-zero-holonomy, T-bbs-wbh-data
- T-bbs-cusp-extreme-types: closed. The cuspidal and extreme BTZ-like types occur at every light-like point, and their suspensions are causal positive HS-spheres. Audit clean
- T-bbs-apex-degree-zero-holonomy: closed. Two links at p̄ of one point agree in piece and type (through the strict germ theorems), so dsPart's precedence is never used. T-bbs-apex-degree-zero's sign question is answered for some move, so the planner may close or re-scope it. OQ-176 stays OPEN. Audit minor
- T-bbs-wbh-data: closed. DSTriangle and the kite data, every N52 identity by norm_num. Audit clean
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: f8505ebc 3b3ea177 032ad9a7 7597633c
- next: T-bbs-thierry-crunch (ready), then T-bbs-wbh-double / -circles and T-bbs-thierry-extreme-realised (their dependencies are done)

## 2026-12-06 · wave of 3 · T-bbs-thierry-crunch, T-bbs-wbh-double, T-bbs-wbh-circles
- T-bbs-thierry-crunch: closed. The antipodal HS-structure makes the double of a hyperbolic triangle a Big Crunch, so case (3) has both its sides. Audit minor
- T-bbs-wbh-double: closed. The double of a de Sitter triangle is a SingularHSStructure on 𝕊², with dsKiteDouble as instance. Audit minor (a duplicate σ lemma, kb 0880)
- T-bbs-wbh-circles: closed. The kite's vertex links are a black hole (btzFuture), a white hole (btzPast) and a degree-2 tachyon that is positive of record, as l.2251 says. Nothing recorded against l.2251. Audit minor (kite corollaries drop the period ends, kb 0880)
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: 23d4d795 50d003ae ea1f0bfd 5cc6559c
- next: T-bbs-wbh-apex and T-bbs-thierry-extreme-realised (their dependencies are done)

## 2026-12-06 · wave of 2 · T-bbs-thierry-extreme-realised, T-bbs-wbh-apex
- T-bbs-thierry-extreme-realised: closed. The suspension of an extreme BTZ-like circle is in case (2) through its second alternative, so case (2) has both alternatives realised. Audit clean
- T-bbs-wbh-apex: closed. The de Sitter double is a singular HS-surface; the kite has a black hole, a white hole and a tachyon (positive of record) as apices. Audit clean
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: ec591705 23778d63 2a9cb0ba
- next: T-bbs-wbh-realised (its dependency is done), case (4)

## 2026-12-06 · wave of 1 · T-bbs-wbh-realised
- T-bbs-wbh-realised: closed. The double of every de Sitter triangle with time-like sides is in case (4) of bbsthm:thierry, causal and IsPositiveGlue. On the kite it has a black hole, a white hole and a tachyon of positive mass. All four cases of bbsthm:thierry now have examples. Audit minor (four not_ helpers renamed)
- DEC-294 (delegated): the statement of record of bbsrem:easy_construct_singular_hyperbolic is its two existence claims, with the printed cut-and-glue read as the double. The row is MARKED
- T-bbs-wbh-kite: done (umbrella)
- gates: lean-gx ✓, roadmap ✓, registers ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: 9c1a6211 b753018f
- next: plan

## 2026-12-06 · plan (BBS, forty-sixth)
- planner: N53. No implication of bbsthm:thierry's classification is closer-sized. The missing pieces are Jordan/Schoenflies separation, the classification of compact 1-manifolds and Poincaré–Hopf.
- Ready:
  - T-bbs-btz-gauge: the Γ_p-invariant gauge at BTZ-like points, the first step of the spiral, l.2029–2031;
  - T-bbs-ds-label-pair: dS² ≅ pairs of distinct points of ∂ℍ²₊, l.2106;
  - T-bbs-pospos-torus: the regular HS-torus of bbsrem:pospos and bbsprop:hyphyp's model.
- Planned: T-bbs-btz-spiral, T-bbs-ds-isotropic-apex-chart, T-bbs-pospos-surgery, T-bbs-photon-apex
- T-bbs-apex-degree-zero: done, as its claims were proved by 3b3ea177. The planner had dropped it as moot
- To check later: l.1235 (c₊ negative), once the wedge chart exists. It is a possible restatement candidate
- gates: roadmap ✓ (no Lean)
- next: wave of the three

## 2026-12-06 · wave of 3 · T-bbs-ds-label-pair, T-bbs-btz-gauge, T-bbs-pospos-torus
- T-bbs-ds-label-pair: closed. l.2106, dS² ≃ₜ pairs of distinct points of ∂ℍ²₊, holds as printed. Audit clean
- T-bbs-btz-gauge: closed. The Γ_p-invariant gauge at BTZ-like points is strictly monotone along isotropic leaves. Audit minor (docstring)
- T-bbs-pospos-torus: closed. The regular HS-torus is a compact quotient with one hyperbolic region of each sign and two de Sitter regions carrying CCCs. Audit minor (checklist)
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: c5278873 8a2d42cf 81675782 0b5029d4
- next: T-bbs-btz-spiral and T-bbs-ds-isotropic-apex-chart (their dependencies are done)

## 2026-12-06 · wave of 2 · T-bbs-btz-spiral, T-bbs-ds-isotropic-apex-chart
- T-bbs-btz-spiral: closed. At a BTZ-like apex every isotropic leaf from the band spirals to p̄: it converges in BiSusp while its lifted point runs to an end of ℝ (l.2029–2030). The index +1 is not formalized. Audit minor
- T-bbs-ds-isotropic-apex-chart: closed, partial. The foliation chart at a degree-2 space-like apex is continuous, an open embedding, and sends leaves to fibres. The time orientation is pointwise only. The planner's ε/−ε swap is corrected. Audit minor (docstring reworded)
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: 26b43703 c2a71e28 65dede2d
- next: plan

## 2026-12-06 · plan (BBS, forty-seventh)
- planner: N54. Ready:
  - T-bbs-ds-apex-chart-orientation: the time orientation across the seam and through p̄, which completes item (iii);
  - T-bbs-btz-spiral-sense: the limit direction of the spiral; the two foliations turn in opposite senses.
- T-bbs-photon-apex is not split yet (degree-0 isolation unsized)
- A proposed delegated input: compact 1-manifolds as a named cited input of orbit-surface-topology (beside DEC-215). Deferred until a target needs it
- gates: roadmap ✓ (no Lean)
- next: wave of the two

## 2026-12-06 · wave of 2 · T-bbs-btz-spiral-sense, T-bbs-ds-apex-chart-orientation
- T-bbs-btz-spiral-sense: closed. The two isotropic foliations spiral around a BTZ-like apex in opposite senses. Audit minor
- T-bbs-ds-apex-chart-orientation: closed. The apex chart's time orientation holds across the seam and through p̄, which completes item (iii). Audit minor
- T-bbs-ds-isotropic-spacelike: done (umbrella). The isotropic foliations at a degree-2 space-like apex, l.2027–2028, are proved apart from « not differentially »
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: 6f64b00a ad641e6a c6e97871
- next: plan

## 2026-12-06 · plan (BBS, forty-eighth)
- planner: N55. Ready:
  - T-bbs-photon-apex-zero: a light-like apex of degree 0 is an isolated photon;
  - T-bbs-pospos-torus-annuli: the torus regions are annuli, with the transverse coordinate σ₁/√|Q|.
- Planned: T-bbs-photon-apex-arcs. T-bbs-pospos-surgery now has a route for causality, but needs gluing for singular HS-structures. No W4 row becomes closer-sized through a named cited input.
- The planner recommended reading « not differentially » (l.2028) as having no statement of record. That is close to dropping a printed claim, so it is left to the author as a question, not ruled
- gates: roadmap ✓ (no Lean)
- next: wave of the two

## 2026-12-06 · wave of 2 · T-bbs-photon-apex-zero, T-bbs-pospos-torus-annuli
- T-bbs-photon-apex-zero: closed. Degree-0 light-like apices (cuspidal, extreme BTZ-like) are isolated photons, as l.1870–1872 says. Audit minor
- T-bbs-pospos-torus-annuli: closed. The four regions of the pospos torus are annuli (DEC-293). Audit clean
- open author question (not ruled): l.2028 « (but not differentially) ». The planner reads it as having no statement of record (differentiability at a singular point is undefined); the author decides whether to drop it
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: c44a744d 10034766 6c33c896
- next: T-bbs-photon-apex-arcs (its dependency is done)

## 2026-12-06 · wave of 1 · T-bbs-photon-apex-arcs
- T-bbs-photon-apex-arcs: closed. At a light-like apex of degree k the photon part is p̄ plus k arcs. In degree 2 (the massless particle) it is an interval, so p̄ is a non-isolated photon. Audit clean
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: d4faddbf 596c6b70
- next: plan

## 2026-12-06 · plan (BBS, forty-ninth) and DEC-295, DEC-296
- planner: N56. Ready:
  - T-bbs-photon-regular-local: regular photons are locally ℝ, plus the compact topology lemma;
  - T-bbs-photon-singular-local: the singular photons under « no degree ≥ 4 »;
  - T-bbs-pospos-return-map: the SL(2,ℝ) return map of the surgery.
- DEC-295 (delegated, factorisation): the compact 1-manifold classification is a named cited input (GX.CompactOneManifoldInput), never an axiom. T-bbs-photon-global is planned after the two local targets
- DEC-296 (delegated): the pospos surgery off x and y is read as a pair gluing through DEC-281's bridge. T-bbs-pospos-regular ready
- Later, for the author: x and y of the pospos surgery are light-like singular points of degree 2 (massless particles), while l.2167–2168 prints « positive tachyons ». A restatement question, to raise when piece (c) is split
- gates: roadmap ✓, registers ✓ (no Lean)
- next: wave of the three (pospos-regular in the next wave: 3 per package)

## 2026-12-06 · wave of 3 · T-bbs-photon-regular-local, T-bbs-photon-singular-local, T-bbs-pospos-return-map
- T-bbs-photon-regular-local: closed. Regular photons lie on embedded lines; the compact photon topology lemma needs no cited input. Audit minor
- T-bbs-photon-singular-local: closed. With no singularity of degree ≥ 4, singular photons are isolated (cuspidal, extreme BTZ-like) or lie on an embedded ℝ (degree 2). Audit clean
- T-bbs-pospos-return-map: closed. The return map of the surgery: destruction above coth(ζ/4), survival below tanh(ζ/4). Which sign of λ is « negative » (l.2168) is not decided. Audit clean
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: 4bbe92a1 899a9882 474e6021 e21dbae7
- next: T-bbs-photon-global (DEC-295; dependencies done) and T-bbs-pospos-regular (DEC-296)

## 2026-12-06 · wave of 2 · T-bbs-photon-global, T-bbs-pospos-regular
- T-bbs-photon-global: closed. On DEC-295's named cited input, the photon part of a compact singular HS-surface with no singularity of degree ≥ 4 is finitely many isolated points plus finitely many disjoint circles. Audit clean. T-bbs-photon-apex (umbrella) done
- T-bbs-pospos-regular: closed. The regular part of the surgered torus is a Hausdorff HS-surface under DEC-296. The sign of the « negative way » (l.2168) is still open. Audit minor
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: 518f2ad0 36d2804b 5e1bed79
- next: plan (pospos pieces (c)–(d) are planner-owned)

## 2026-12-06 · plan (BBS, fiftieth)
- planner: N57. The pospos pieces are stated in λ for both signs, so nothing waits on l.2168's sign. The closed leaves are destroyed exactly when λz₀ > tanh(ζ/4); this sharpens « sufficiently big ».
- Ready:
  - T-bbs-pospos-threshold: the exact threshold;
  - T-bbs-pospos-link: the light-like degree-2 link at x and the cut-open chart.
- Planned: T-bbs-pospos-complete and T-bbs-pospos-leaf-return
- Side finding: completing the surgery at x needs P parabolic, as printed; HSPosposGlue's wider P (any element fixing the ray) cannot be completed when P is a boost
- No W4 row becomes closer-sized
- gates: roadmap ✓ (no Lean)
- next: wave of the two

## 2026-12-06 · wave of 2 · T-bbs-pospos-threshold, T-bbs-pospos-link
- T-bbs-pospos-threshold: closed. The closed leaves die exactly when λz₀ > tanh(ζ/4), and the bound is sharp. Audit clean
- T-bbs-pospos-link: closed. The link at the pospos photon is light-like of degree 2, its flag set by the sign of λ, with the cut-open cone chart. Audit minor (local instance)
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: 87044adc bed0999e 978c4c27
- next: T-bbs-pospos-complete (its dependency is done)

## 2026-12-06 · wave of 2 · T-bbs-pospos-complete, T-bbs-pospos-leaf-return
- T-bbs-pospos-complete: closed. The surgered torus, completed at x and y, is a compact singular HS-surface with two light-like degree-2 apices, glued by P. It is built by direct gluing; the global isomorphism with DEC-296's PosposGlue.Space is a follow-up for the planner (kb 0962). Audit minor
- T-bbs-pospos-leaf-return: closed. The return map along future leaves is B_ζ⁻¹P. In the library's frames, destruction holds for parab λ when λ < −tanh(ζ/4); a fact for the author's l.2168 question. Audit clean
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: d0eb63da 0c36ad6c 4bb98aac
- next: plan (the iso follow-up, then T-bbs-pospos-surgery's assembly (d))

## 2026-12-06 · plan (BBS, fifty-first)
- planner: N58. Ready:
  - T-bbs-pospos-iso: PosposGlue.Space ≅ the completed surface minus x̄, ȳ, carrying leafReturn over;
  - T-bbs-ds-label-causal: the label arc shrinks along causal steps;
  - T-bbs-pospos-conjugacy: an increasing h > id is conjugate to a translation.
- Planned: T-bbs-pospos-causal, no CCC in the surgered de Sitter region for λ < −tanh(ζ/4)
- Finding (N58 § 4): the printed surgery touches one de Sitter component only. The other keeps its closed leaves, so the whole surface is not causal, and is not yet a counterexample to bbsprop:hyphyp. A delegated reading (surgery in both components) is proposed for later and not recorded now
- gates: roadmap ✓ (no Lean)
- next: wave of the three

## 2026-12-06 · wave of 3 · T-bbs-ds-label-causal, T-bbs-pospos-conjugacy, T-bbs-pospos-iso
- T-bbs-ds-label-causal: closed. The label arc shrinks along causal steps. Audit clean
- T-bbs-pospos-conjugacy: closed. A lift above the identity is conjugate to a translation; for the pospos return map this holds iff λz₀ > tanh(ζ/4). Audit minor
- T-bbs-pospos-iso: closed. DEC-296's surgered surface is the completed surface minus its apices, and leafReturn carries over. Audit clean
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: a9fe8683 429ccd4f 7d7e1ab3 6386f579
- next: T-bbs-pospos-causal (dependencies done)

## 2026-12-06 · wave of 1 · T-bbs-pospos-causal
- T-bbs-pospos-causal: closed. For λ < −tanh(ζ/4), no closed causal curve meets the surgered de Sitter region, on the surgered and the completed surface. This is l.2170–2171's « therefore causal », in the library's λ. bbsrem:pospos curated partial with the whole chain; open: the sign of l.2168 (the author's), « every leaf joins the boundaries », and the other component. Audit minor
- gates: lean-gx ✓, roadmap ✓; hub FAIL lines: only the known papers/bbs restate red and test_no_model_in_gates, which reruns it
- commits: fe11cd30 9385cb91
- next: plan

## 2026-12-06 · plan (BBS, fifty-second)
- planner: N59. Ready:
  - T-bbs-pospos-survival: a CCC through the cut leaf for λ ≥ −tanh(ζ/4), making « some CCC meets D′ » sharp;
  - T-bbs-pospos-torus-swap: the involution τ of the torus that swaps the two de Sitter regions.
- Needs-ruling: T-bbs-pospos-both (surgery in both components). The delegated DEC row is held until the finding behind it is formal: that the printed one-component surgery leaves closed leaves in the other component. A corrected form is ruled on a proved finding
- gates: roadmap ✓ (no Lean)
- next: wave of the two

## 2026-12-05 21:10 · wave of 2 · T-bbs-pospos-torus-swap, T-bbs-pospos-survival
- T-bbs-pospos-torus-swap: closed (bbsrem:pospos stays partial); audit clean (round 1). R_pi swaps the two de Sitter regions by an HS-automorphism.
- T-bbs-pospos-survival: closed (bbsrem:pospos partial); audit clean (round 1). Sharp dichotomy at lambda = -tanh(zeta/4); D_J keeps a CCC for every lambda (hasCCC_otherComponent), the one-component finding T-bbs-pospos-both waits on.
- gates: lean-gx ✓, roadmap ✓, atlas ✓, hub: no new red of this wave (gate-tests and papers-check red only from the bbs restate register, OQ-116/120/131 no longer OPEN, /restate's uncommitted work)
- commits: ef4d2192 9e19ddf6, ledgers c953448a
- next: write the delegated DEC for T-bbs-pospos-both (N59 § 6) and move it ready; else plan

## 2026-12-05 21:30 · plan (BBS, fifty-third)
- DEC-297 (delegated, DEC-213): the necessity surface of bbsrem:pospos has the surgery in both de Sitter components (tau-transport); justified by hasCCC_otherComponent; the l.2168 sign stays the author's. T-bbs-pospos-both ready (6e42eb99).
- planner: N60. Ready:
  - T-bbs-pospos-both, refined: the N59 Fin 3 route is replaced by a tau-double of the singly surgered surface, a two-piece gluing;
  - T-bbs-pospos-regions: the surgered region is connected, the rest are annuli;
  - T-bbs-pospos-leaf-future: future leaves from the cut leaf reach a photon.
- Planned: leaf-past, both-causal, both-complete, both-regions; T-bbs-pospos-counterexample (planner).
- gates: roadmap ✓ (no Lean), atlas ✓
- next: wave of the three (lean-gx)

## 2026-12-22 · merge of interrupted work · T-bbs-pospos-regions, T-bbs-pospos-both, T-bbs-pospos-leaf-future
- The /atlas-team sessions of 2026-12-05 died before integrating; their files sat uncommitted and unleased. Merged at the author's request from an /ett-programme session.
- T-bbs-pospos-regions: audit clean (AUDIT-1 of 12-05). The de Sitter regions of DEC-296's surface are region and regionMinus (dsRegions_eq). Graduated.
- T-bbs-pospos-both: audited today, minor (checklist wording). DEC-297's τ-double S₂, Hausdorff, regular, an involution exchanging D′_I and D′_J. Graduated.
- T-bbs-pospos-leaf-future: the file needed no fixes; REPORT written and audited today, minor (the monotone ray is claimed for photon_end only; docstring and REPORT reworded). The roadmap's exit condition was one step early in the library's frame (mem_exitArc_parab_iff). Graduated.
- bbsrem:pospos stays partial; the sign of l.2168 is the author's. The three bbs restatement entries blocked on OQ-116/120/131 (ruled since) were reverted to found for /restate.
- gates: lean-gx ✓, roadmap ✓; commits d35a77c5 b3a495cf (+ statuses)
- next: T-bbs-pospos-both-causal, -both-complete, -both-regions, -leaf-past, as `wave` gives them.

## 2026-12-22 23:21 · plan (BBS, fifty-fourth)
- planner: N61. Ready, seven closers in lean-gx:
  - T-bbs-pospos-both-causal, -both-complete, -both-regions, -leaf-past, refined against the graduated Lean. Corrected: leaf-past's exit condition is at the label itself (N60 was one step late); D.N does not separate the completed double, a smaller neighbourhood does;
  - T-bbs-pospos-leaf-cover: every leaf of the region meets the cut leaf;
  - T-bbs-hcausal-pillow: the torus modulo its involution, a candidate refutation of bbsdef:Hcausal's « in other words » for HS-spheres (on paper only so far);
  - T-bbs-ads-btz-regular-part: the glued W is E/⟨γ₀⟩.
- Planned: leaf-every, both-assembly, hcausal-pillow-sphere, ads-btz-space.
- DEC-314 (readings for the counterexample to bbsprop:hyphyp) and DEC-315 (the space ℬ), delegated.
- To curate at the next integration: bbsrem:pospos's blocked_on is stale (surgery in both components done, photon collars not needed).
- gates: roadmap ✓, registers ✓ (no Lean), atlas ✓; the full hub gate was not run
- next: `roadmap.py wave --owner closer`: both-causal, hcausal-pillow, leaf-past (without --owner, five master and builder targets fill the wave and only one closer is chosen)

## 2026-12-22 23:54 · wave of 3 · T-bbs-pospos-both-causal, T-bbs-pospos-leaf-past, T-bbs-hcausal-pillow
- T-bbs-pospos-both-causal: closed (bbsrem:pospos stays partial); audit minor (round 1), fixed. DEC-297's S₂ is causal iff λ < −tanh(ζ/4); otherwise a CCC in each surgered region. The CCCs are not shown to be leaves of 𝓕₂.
- T-bbs-pospos-leaf-past: closed (bbsrem:pospos stays partial); audit minor (round 1), fixed. The past half for the leaves through the cut leaf, by N61's corrected exit condition.
- T-bbs-hcausal-pillow: closed; audit minor (round 1), fixed. FINDING: the « in other words » of bbsdef:Hcausal (l.1120–1125) is false for closed surfaces, connected and positive ones included. Orientation (l.949) is argued, not formalized; HS-spheres are not claimed (T-bbs-hcausal-pillow-sphere). Registered as found for /restate, so T-restate-held-curation no longer has bbsdef:Hcausal to seed.
- Citation: the « negative way » is on l.2169, not l.2168; fixed in the strict docstrings and the curation. DEC-297, DEC-314 and N61 keep l.2168 (append-only records).
- gates: lean-gx ✓, roadmap ✓, atlas ✓, restate ✓, hub: all green (make rc 0)
- commits: a95958d2 (citations) 64195f6f dfbfe5c9 6affa0a1, ledgers ac0d2d14
- wall time: 23:23–23:54; agents in parallel: 3
- next: `wave --owner closer`: both-complete, both-regions, then leaf-cover or ads-btz-regular-part

## 2026-12-23 00:14 · wave of 3 · T-bbs-pospos-both-complete, T-bbs-pospos-both-regions, T-bbs-pospos-leaf-cover
- T-bbs-pospos-both-complete: closed (bbsrem:pospos stays partial); audit clean (round 1). S̄₂ is compact with exactly four singular points, S₂ is its complement.
- T-bbs-pospos-both-regions: closed (bbsrem:pospos stays partial); audit minor (round 1), fixed. Two de Sitter regions, one hyperbolic annulus of each sign, explicit common photons; « adjacent » is not claimed.
- T-bbs-pospos-leaf-cover: closed (bbsrem:pospos stays partial); audit minor (round 1), fixed. Every leaf of the region meets the cut leaf, for every λ.
- Promoted, dependencies done and scopes complete (N61): T-bbs-pospos-leaf-every, T-bbs-pospos-both-assembly, T-bbs-hcausal-pillow-sphere.
- gates: lean-gx ✓, roadmap ✓, atlas ✓, restate ✓, hub: all green (make rc 0)
- commits: 115a81fa 2bbc54d7 ab790747, ledgers eae36335
- wall time: 23:56–00:14; agents in parallel: 3
- next: `wave --owner closer`: pillow-sphere, ads-btz-regular-part, then leaf-every or both-assembly

## 2026-12-23 00:52 · wave of 3 · T-bbs-ads-btz-regular-part, T-bbs-hcausal-pillow-sphere, T-bbs-pospos-leaf-every
- T-bbs-ads-btz-regular-part: closed (bbsrem:open_domain_intersection_future stays partial); audit minor (round 1), fixed. l.1382–1383 at the geodesic of record.
- T-bbs-hcausal-pillow-sphere: closed; audit minor (round 1), fixed, one corollary added. FINDING: the « in other words » of bbsdef:Hcausal fails for positive HS-spheres, links of singular AdS spacetimes; under the restriction of l.1109–1112 to surfaces without CCC it is true but says nothing about CCCs. Orientation is argued, not formalized.
- T-bbs-pospos-leaf-every: closed (bbsrem:pospos stays partial); audit minor (round 1), fixed. « Every leaf joins the two boundary components », in λ < −tanh(ζ/4), by DEC-316.
- DEC-316 (delegated): the boundary components of l.2169–2171 contain x and y.
- Promoted: T-bbs-ads-btz-space (dependency done, DEC-315). For the next plan: T-bbs-hcausal-sphere looks answered by T-bbs-hcausal-pillow-sphere.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, hub: all green (make rc 0)
- commits: 361704a2 (DEC-316) e7d71595 46fc95f8 5adb8dd1, ledgers cd7e63f8
- wall time: 00:17–00:52; agents in parallel: 3
- next: `wave --owner closer`: both-assembly, ads-btz-space; then plan

## 2026-12-23 01:18 · wave of 2 · T-bbs-pospos-both-assembly, T-bbs-ads-btz-space; atlas overlay
- T-bbs-pospos-both-assembly: closed (bbsrem:pospos stays partial); audit minor (round 1), fixed by the closer, connectedness added. One completed S̄₂ carries every fact the counterexample to bbsprop:hyphyp uses.
- T-bbs-ads-btz-space: closed (bbsrem:open_domain_intersection_future stays partial); audit minor (round 1), fixed. ℬ ≅ S² × ℝ.
- T-bbs-hcausal-sphere: done, answered by the two pillow targets.
- OQ-179 (the author's, no proof waits): the sign of positivity at light-like singularities. It decides whether S̄₂ shows positivity necessary, or bbsprop:hyphyp false as printed.
- T-atlas-overlay-refresh (standing, stays ready), by the master: lean-gx at e2b022ad (bbs 42 → 106 edges) and lean-benzecri; the page was built, its headless check was not run.
- For the plan, from the audit, what T-bbs-pospos-counterexample still needs: H̄ (DEC-314 (b)) and H̄ = H on S̄₂; Circle × ℝ is not homeomorphic to ℝ² (new to the library); the restatement through IsBTZLikeAt and IsExtremeBTZLikeAt; the statement of record.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, hub: all green (make rc 0)
- commits: 4bf22a3c (OQ-179) 54bec7c9 e2b022ad, ledgers 14bc359d
- wall time: 00:54–01:18; agents in parallel: 2
- next: plan (BBS, fifty-fifth): no closer target is ready

## 2026-12-23 01:36 · plan (BBS, fifty-fifth)
- planner: N62. Ready, five closers in lean-gx, pairwise independent:
  - T-bbs-pospos-counterexample (now a closer's): the conclusion of bbsprop:hyphyp fails on the causal S̄₂, with IsPositive and ¬ IsPositiveGlue in one theorem; includes « an annulus is not a disk », by lifting through Circle.exp;
  - T-bbs-ads-btz-line-chart: one cone chart covers each of the lines c, c₊ of ℬ;
  - T-bbs-pospos-closed-leaves: l.2168–2169, two CCC that are leaves, for λ > −tanh(ζ/4);
  - T-bbs-region-frontier, T-bbs-photon-sides: the frontier of a disk or annulus region, and the one region on each side of a circle of photons.
- Planned: T-bbs-ads-btz-singular, T-bbs-ads-tachyon-line, T-bbs-thierry-assembly. N62 § 4 corrects N53 § 1: the printed proof of bbsthm:thierry needs no separation theorem on the sphere, given its three inputs.
- DEC-317 (the singular structure of ℬ) and DEC-318 (the implication to bbsthm:thierry), delegated.
- T-bbs-pospos-surgery is to be marked done after the counterexample and closed-leaves.
- gates: roadmap ✓, registers ✓ (no Lean), atlas ✓; the full hub gate was not run
- next: `wave --owner closer`: pospos-counterexample, ads-btz-line-chart, pospos-closed-leaves

## 2026-12-23 02:11 · wave of 3 · T-bbs-pospos-counterexample, T-bbs-ads-btz-line-chart, T-bbs-pospos-closed-leaves
- T-bbs-pospos-counterexample: closed (bbsprop:hyphyp, bbsrem:pospos stay partial); audit minor (round 1), fixed by the closer. FINDING: without positivity of record the conclusion of bbsprop:hyphyp fails on a closed connected causal surface, which is IsPositive. Its sense is OQ-179. Evidence read off the text (not formalized): the sign step of the printed proof (l.2131–2146), l.2167–2171, l.1286–1293 and l.1445–1447 agree with the convention of record; only the literal definition (l.896–901, l.915, l.919–921) goes the other way.
- T-bbs-ads-btz-line-chart: closed; audit minor (round 1), fixed. One chart along each line of ℬ, both signs.
- T-bbs-pospos-closed-leaves: closed (bbsrem:pospos stays partial); audit minor (round 1), fixed by the closer. Exactly 2, 1, 0 closed leaves.
- The audit found bbsrem:pospos less complete than N62 § 2 says: new planned targets T-bbs-pospos-normalisation (an arbitrary photon x) and T-bbs-pospos-single-completed, for the next plan to refine.
- Promoted: T-bbs-ads-btz-singular (dependency done, DEC-317).
- gates: lean-gx ✓, roadmap ✓, atlas ✓, restate ✓; hub: papers-check red on barbot, ers-predictability, ett, sbierski-mghd, sbierski-schwarzschild only. Not this wave's: /ett-programme committed into lean-causal at 02:03 (1f06c884) during the gate and has not rebuilt those ledgers.
- commits: ff1aebbc 94a3bf66 030538c3, ledgers 95018d44
- wall time: 01:39–02:11; agents in parallel: 3
- next: `wave --owner closer`: ads-btz-singular, region-frontier, photon-sides; then plan

## 2026-12-23 03:01 · wave of 3 · T-bbs-ads-btz-singular, T-bbs-region-frontier, T-bbs-photon-sides; re-audit of thirteen targets
- T-bbs-ads-btz-singular: closed (bbsrem:open_domain_intersection_future stays partial); audit minor (round 1), clean (round 2). ℬ is a singular AdS spacetime, c past and c₊ future BTZ-like.
- T-bbs-region-frontier: closed; audit minor (round 1), clean (round 2).
- T-bbs-photon-sides: closed, with GX/BBS/HSAnnulusSides.lean added; audit minor (round 1 and 2; the last two points are wording, applied as the auditor wrote them). l.2068 is proved without positivity when no photon has degree ≥ 4.
- PROCESS. Twelve targets of this session had been graduated on a minor audit plus fixes, without a second audit. Re-audited (AUDIT-2 of thirteen targets, T-bbs-ads-btz-line-chart included): no wrong Lean statement; eleven clean, two with wrong prose (a docstring of AdSBTZRegularPart, a REPORT line). The master's own text had errors: OQ-179 had l.1304–1305 on the wrong side, and some twenty loose or out-of-date sentences, line numbers and pointers in curation, kb and docstrings. Corrected in d8e881f3 and a2a19790. From now on: nothing graduates before a clean last audit, and the master's ledger text goes to the auditor first.
- DEC-319: errata to DEC-297, DEC-314, DEC-315, no reading changed.
- OQ-179 rewritten: it lists the evidence of both sides and what each answer entails (the literal reading reverses DEC-232 and DEC-250 (b)).
- An agent ran a broad pkill that may have ended two waiting shells of another session; pkill and kill are now forbidden in every dispatch. The OQ-179 job pushed the wave's commits before the hub gate had ended; the gate is green.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, hub: all green (make rc 0)
- commits: 2ce7bc8d 305b7002 193c324d d8e881f3 (corrections) a2a19790 (OQ-179, DEC-319), ledgers 7d1fbea6
- wall time: 02:13–03:01; agents in parallel: 3
- next: plan (BBS, fifty-sixth): no closer target is ready. To refine: T-bbs-thierry-assembly (its dependencies are done), T-bbs-pospos-normalisation, T-bbs-pospos-single-completed, T-bbs-ads-tachyon-line, T-bbs-ads-btz-lines

## 2026-12-23 03:13 · plan (BBS, fifty-sixth)
- planner: N63. Ready, six closers in lean-gx, pairwise independent: T-bbs-region-graph, T-bbs-annulus-fill (the two lemmas T-bbs-thierry-assembly lacks), T-bbs-leaf-not-trapped (towards bbscor:Lclosed, without Poincaré–Bendixson), T-bbs-pospos-normalisation, T-bbs-pospos-single-completed, T-bbs-pospos-leaf-closure (what bbsrem:pospos lacks, clause table in N63 § 2).
- Held: T-bbs-thierry-assembly (its two lemmas), T-bbs-leaf-ends-regular, the tachyon targets, T-bbs-ads-general-geodesic (promotable as they are), T-bbs-ads-btz-metric (a planner's).
- N63 corrects N62: the assembly also needs CompactOneManifoldInput (DEC-295), and bbsrem:pospos lacked two more clauses (l.2163–2164, l.2166).
- For the author once it is proved (numerical so far): c and c₊ of the tachyon spacetime have the same sign, so l.1233 and l.1235 cannot both hold.
- gates: roadmap ✓ (no Lean), atlas ✓; the full hub gate was not run
- next: `wave --owner closer`: region-graph, leaf-not-trapped, annulus-fill

## 2026-12-23 03:44 · wave of 3 · T-bbs-annulus-fill, T-bbs-region-graph, T-bbs-leaf-not-trapped
- T-bbs-annulus-fill: closed; audit minor (round 1), clean (round 2). two_isolated_sphere has no instance on an HS-surface in Lean; the auditor's candidate (the double of a triangle with two photon vertices) is not formalized.
- T-bbs-region-graph: closed; audit minor (round 1), clean (round 2). With T-bbs-annulus-fill, the two lemmas T-bbs-thierry-assembly lacked.
- T-bbs-leaf-not-trapped: closed (bbscor:Lclosed becomes partial); audit minor (round 1), clean (round 2). Causality in place of Poincaré–Bendixson.
- Findings on the paper, none an error of substance: l.2042–2043, the sequences (t_n) must tend to ∓∞; l.2215–2227, details of counts not written out.
- The master's ledger text was audited before it was applied; three corrections taken.
- Promoted, dependencies done and scopes complete (N63): T-bbs-thierry-assembly (DEC-318), T-bbs-leaf-ends-regular.
- gates: lean-gx ✓, roadmap ✓, atlas ✓, restate ✓; hub: gate-tests red on four tests of tests/test_programme.py only (DualRuleCoverage). Not this wave's: /ett-programme holds that file and lean-causal, and was changing both during the gate.
- commits: 95e651f8 2d6fc141 7a14a1c8, ledgers 1a5c19e8
- wall time: 03:16–03:44; agents in parallel: 3
- next: `wave --owner closer`

## 2026-12-23 04:55 · wave of 3 · T-bbs-pospos-normalisation, T-bbs-leaf-ends-regular, T-bbs-pospos-single-completed
- T-bbs-leaf-ends-regular: closed (bbscor:Lclosed stays partial); audit major (round 1, for one false remark on the paper: l.1907–1912 and l.2146–2148 have the local arguments said to be missing), wording only (round 2), applied. bbscor:Lclosed holds for a region without singular point in its closure, but for the circle.
- T-bbs-pospos-normalisation: closed (bbsrem:pospos stays partial); audit minor (round 1), clean (round 2). Any photon of the past boundary of D_I, any parabolic, exactly one λ.
- T-bbs-pospos-single-completed: closed (bbsrem:pospos stays partial); audit minor (round 1), clean (round 2), with three lemmas added: the ends on the two circles, the cut as the closure of L, the closed leaves before the surgery.
- The round-2 audit of single-completed found that HSPosposNormalisation did not compile once renamed to GX (two names captured): fixed at graduation. The master's scaffold → strict rename has to be compiled before the gate.
- Left of bbsrem:pospos: T-bbs-pospos-leaf-closure (ready), the new T-bbs-pospos-general (planned), the sign of l.2168–2169 and OQ-179 (the author's).
- gates: lean-gx ✓, roadmap ✓, atlas ✓, restate ✓, hub: all green (make rc 0)
- commits: 0c71f031 b3b743bd b3d30e83, ledgers 25244f1c
- wall time: 03:47–04:55; agents in parallel: 3
- next: `wave --owner closer`: thierry-assembly, pospos-leaf-closure; then plan

## 2026-12-23 05:59 · wave of 3 · T-bbs-thierry-assembly, T-bbs-pospos-leaf-closure, T-bbs-ads-general-geodesic
- T-bbs-thierry-assembly: closed as an implication (bbsthm:thierry is not proved and stays unmarked, DEC-318); audit minor (round 1), clean (round 2). What is left of the theorem is its three inputs: bbscor:de_sitter_region_homeomorphic, bbsprop:hyphyp, bbscor:Lclosed.
- T-bbs-pospos-leaf-closure: closed (bbsrem:pospos stays partial); audit minor (round 1), minor (round 2: two sentences of the REPORT only, applied verbatim). A leaf exceptional on both sides exists at λ = −coth(ζ/2).
- T-bbs-ads-general-geodesic: closed (bbsrem:open_domain_intersection_future stays partial); audit minor (round 1), clean (round 2). The « up to an isometry the library does not provide » of DEC-275 (b) is lifted for the data; the statements on ℬ are T-bbs-ads-general-btz.
- For the next plan: AUDIT-1 of T-bbs-pospos-leaf-closure, master_text.roadmap_general, is a sentence to append to the evidence of T-bbs-pospos-general.
- Remarks on the text for the author: l.1206–1207 (the indexation depends on the orientation of c; no consequence below), l.2216–2217 (a cusp in H̄), l.2036–2038 (a disc or a sphere without BTZ-like point).
- A closer's hung shell held the hand-back of T-bbs-pospos-leaf-closure for 18 minutes; it could have overwritten the file, which the closer had made read-only.
- gates: lean-gx ✓, roadmap ✓, atlas ✓, restate ✓, hub: red twice on five papers built from lean-causal (ett, barbot, ers-predictability, sbierski-mghd, sbierski-schwarzschild), and on gate-tests, which runs the same check: their ledgers record 9afc6f0a and /ett-programme committed 0b91b915 (one design note) at 05:46, during the first run. Not from this wave, whose commits touch no lean-causal path; reported to that loop. Everything else green
- commits: 2c50955a f8c8a015 8ed4e37f, ledgers 2ddadcf2
- wall time: 05:00–05:59; agents in parallel: 3
- next: plan (fifty-seventh BBS plan): split T-bbs-pospos-general, promote the AdS targets

## 2026-12-23 06:14 · plan (BBS, fifty-seventh)
- called by rule 2: no ready closer target. Note N64 of papers/bbs/NOTES-3+1.md; 16 targets added, six closers ready.
- bbsthm:thierry: its input (I3) reduces to one local property (« sink ») at three kinds of singular points; (I1) would follow from (I3) by a fibration over a circle, without the index formula; (I2) for a region without singular point in its closure needs bbsprop:hypdegree0, of which nothing is in the hub. All of it is the planner's reasoning, not compiled.
- corrects N63 § 4: bbscor:Lclosed is not a local matter when T has space-like points of degree 2 (a leaf closed through one). Argued, not proved: T-bbs-lclosed-tachyon-cycle.
- T-bbs-pospos-general split in three; T-bbs-ads-tachyon-space promoted.
- rulings proposed and not yet taken: N64 § 6 (a) (tachyon spacetime, ℬ for the general data), needed by no ready target, and (b) (closed leaves through a space-like point).
- stale prose in the bbs curation, to correct with the next integration: bbsprop:hypdegree0, bbscor:de_sitter_region_homeomorphic, bbsthm:converse, bbsrem:theorem_despite_terminology_inspired, bbscor:Lclosed, bbsrem:kind_singularity_appears_several, bbsprop:hyphyp.
- atlas: the Lean overlay of bbs, btz, gx refreshed at 8ed4e37f.
- gates: roadmap ✓, atlas ✓; papers-check red on papers/ett only (its ledger is behind /ett-programme's work in progress; this commit touches no Lean and nothing of that paper). This line first said « papers-check ✓ »: it was written before the result, and the push went out with it.
- next: wave 10: T-bbs-leaf-sink-btz, T-bbs-leaf-sink-lightlike, T-bbs-leaf-sink-extreme

## 2026-12-23 06:47 · wave of 3 · T-bbs-leaf-sink-btz, T-bbs-leaf-sink-lightlike, T-bbs-leaf-sink-extreme
- all three closed; audits minor (round 1), then target clean or one-line texts, applied verbatim (round 2). At the BTZ-like, extreme BTZ-like and light-like points a half-leaf that accumulates there ends there, and one of the other time direction does not accumulate there. No positivity used.
- bbscor:Lclosed stays partial. Left: the space-like points of degree 2 (T-bbs-apex-flow-box, T-bbs-leaf-trapped-extended), the assembly (T-bbs-leaf-ends-no-tachyon), the circle of photons.
- one leaf ray shared by two of the three files; the third keeps its own (injectivity proved, not assumed).
- DEC-320 (delegated): the structures of record of the tachyon spacetime and of ℬ for the general data; unblocks T-bbs-ads-general-btz. 28 outdated sentences of the bbs curation corrected, read by a second auditor, who changed four of them.
- for the next plan: STALE-ROWS remarks: the evidence of T-bbs-ds-annulus-full-turn (« none in the library »: GX/BBS/PhotonCircles.lean has the structure on a circle without singular point); T-bbs-s7-surgery-key cites l.3005–3008 for l.3009–3010; T-bbs-ads-tachyon-singular must prove independence of the strip width δ.
- gates: lean-gx ✓, roadmap ✓, atlas ✓, restate ✓; hub red on papers/ett and papers/sbierski-mghd, and on gate-tests, which runs the same check: /ett-programme has uncommitted work in lean-causal and papers/sbierski-mghd. No commit of this wave touches them.
- commits: 011a5be8 (DEC-320, curation) 9dee5657 c20de3f3 5e89733a, ledgers a7fb47ba
- wall time: 06:15–06:47; agents in parallel: 3 closers, 4 auditors
- next: T-bbs-line-foliation, T-bbs-apex-flow-box, T-bbs-ads-tachyon-space

## 2026-12-23 07:27 · wave of 3 · T-bbs-apex-flow-box, T-bbs-leaf-ends-no-tachyon, T-bbs-line-foliation
- T-bbs-leaf-ends-no-tachyon: closed; audit minor (round 1), Lean clean (round 2). bbscor:Lclosed holds for a de Sitter region whose singular points are BTZ-like; hence (I3) of bbsthm:thierry for a surface all of whose regions are such. Neither positivity nor Poincaré–Bendixson. bbscor:Lclosed stays partial: the regions with a space-like point of degree 2.
- T-bbs-apex-flow-box: closed; audit minor (round 1), clean (round 2). The half-leaves that accumulate at such a point without ending there are not treated.
- T-bbs-line-foliation: closed with a corrected scope; audit minor (rounds 1 and 2). The planner's statement omitted « connected fibres » and was false (TwoLines); title and evidence corrected, and the two consumers told what is left to them. dS² is filed as its instance.
- promoted: T-bbs-ds-region-annulus, T-bbs-leaf-trapped-extended.
- gates: lean-gx ✓, roadmap ✓, atlas ✓, restate ✓; hub red on papers/sbierski-schwarzschild only, where /ett-programme has an uncommitted ledger.toml. No commit of this wave touches it.
- commits: c12ffad6 10c2773e 716ebb57, ledgers 9c64cdf6
- wall time: 06:50–07:27; agents in parallel: 3
- next: T-bbs-ds-region-annulus, T-bbs-leaf-trapped-extended, and one AdS target

## 2026-12-23 08:22 · wave of 3 · T-bbs-ads-tachyon-space, T-bbs-leaf-trapped-extended, T-bbs-ds-region-annulus
- T-bbs-ds-region-annulus: closed; audit minor (rounds 1 and 2: docstrings, then kb texts). A de Sitter region (no closed causal curve, no photon of degree ≥ 4, singular points BTZ-like) whose closure meets a circle of photons is Z × ℝ off its BTZ-like point, without the index formula. bbscor:de_sitter_region_homeomorphic partial.
- T-bbs-leaf-trapped-extended: closed; audit minor (rounds 1 and 2, exact pairs, the predicted sha256 checked). Its instance of the second alternative is a regular point declared singular on a non-compact surface: nothing on the corollary. The planned title of T-bbs-leaf-ends-general corrected.
- T-bbs-ads-tachyon-space: closed; audit minor (round 1), clean (round 2). The homeomorphism DEC-320 (a) names.
- WRONG STATUS PUBLISHED, corrected: bbsthm:thierry was shown « closed » in the ledger and on the public atlas from 1a5c19e8 (03:35 UTC) to 04af1c87 (about 08:00 UTC), and bbsrem:pospos too. The master attached Lean files to the row without lean_proved_override, and ledger.py calls such a row closed. Found by the auditor of T-bbs-ds-region-annulus. A review of the 192 closed rows of bbs, gx, btz made seven more partial (d31a1df4); ledger.py check now fails on a row closed by default or closed with a blocked_on, with two breakages in its fixture.
- to do: remove the bold of the label at GX/BBS/StableClass.lean l.39 (an accidental mark, bbsrem:stablecausal); mark and audit bbsrem:easy_construct_singular_hyperbolic (DEC-294) or leave it partial; bucket « A » for the marked rows of bbs.
- promoted: T-bbs-ds-region-shapes, T-bbs-ds-annulus-full-turn, T-bbs-ads-tachyon-line. T-bbs-tachyon-cycle-positive is to be sized by the next plan.
- gates: lean-gx ✓, roadmap ✓, atlas ✓, restate ✓, hub: all green, before and after the change of the check
- commits: 70200be8 3da05676 e0b9518a, ledgers d739b21a, statuses 04af1c87 d31a1df4
- wall time: 07:29–08:22; agents in parallel: 3
- next: the three promoted targets

## 2026-12-23 09:33 · wave of 3 · T-bbs-ds-region-shapes, T-bbs-ds-annulus-full-turn, T-bbs-ads-tachyon-line
- T-bbs-ds-region-shapes: closed, more than asked; audit minor (rounds 1 and 2, exact pairs, predicted sha256 checked). Under its hypotheses a de Sitter region is an annulus or a disc with one BTZ-like point; two isolated ends never occur without a singular point of another kind. bbsthm:thierry for a surface of the class: only (I2) and the cited input are left (thierry_of_hyphyp). Not a proof of the theorem; both rows partial.
- T-bbs-ds-annulus-full-turn: closed; audit minor (rounds 1 and 2, texts). The de Sitter half of bbsprop:hyphyp for a region without singular point in its closure. The other half is bbsprop:hypdegree0, of which nothing is in Lean; its roadmap block now states the hypotheses in full.
- T-bbs-ads-tachyon-line: closed; audit minor (round 1), then a second auditor who recomputed the signs from the text alone. The two singular lines have the same sign in each convention: OQ-187, to the author, with OQ-179. The closer corrected a sentence of the first auditor before it went to the author (in the literal convention l.1235–1237 stands, reason included).
- a remark for the author on l.2191–2192 (a white hole and a black hole need a third singularity), not an error.
- not_degreeZero_of_adjacent was left out of the decls of bbsprop:hyphyp: tools/restate.py reads a name starting with not_ as a refutation.
- new planned target T-bbs-ads-photon-lines (l.1429, the light-like lines); promoted: T-bbs-ads-tachyon-singular.
- gates: lean-gx ✓, roadmap ✓, atlas ✓, restate ✓; hub red on ett, ers-predictability, sbierski-mghd, sbierski-schwarzschild (ledger drift: /ett-programme has uncommitted work in lean-causal, on which they are built) and on gate-tests, which runs the same check. No commit of this wave touches them.
- commits: a03e8ba1 143aa324 1e1aa3ae, ledgers 74275140
- wall time: 08:24–09:33; agents in parallel: 3 closers, then auditors
- next: plan (fifty-eighth, BBS): bbsprop:hypdegree0 and the tachyons in bbscor:Lclosed

## 2026-12-23 09:53 · plan (BBS, fifty-eighth)
- called because the main line had no ready target. Note N65 of papers/bbs/NOTES-3+1.md; 17 targets added, six closers ready, T-bbs-hypdegree0 now a closer assembly.
- bbsprop:hypdegree0: a proof on paper (N65 § 2), for a circle of photons without singular point, by the exponential map from a photon and the re-cutting of the cone points; no shortest loop, no cited theorem. Not compiled. The master checked the statement, not the proof, by Gauss–Bonnet.
- (I2) for the class of thierry_of_hyphyp: only the regions between two circles of photons need it; with light-like points on them the de Sitter-side structure is needed (planned).
- rulings proposed, needed by no ready target: N65 § 8 (a) (the two ℝP¹-structures, hyperbolic side of record), N64 § 6 (b).
- atlas: the Lean overlay of bbs, btz, gx refreshed at 1e1aa3ae.
- gates: roadmap ✓, atlas ✓, papers-check red on papers/ers-predictability papers/ett papers/sbierski-mghd papers/sbierski-schwarzschild  (no Lean changed)
- next: wave 14: T-bbs-hyp-complete, T-bbs-hyp-exp-disc, T-bbs-cone-recut

## 2026-12-23 10:52 · wave of 3 · T-bbs-hyp-exp-disc, T-bbs-hyp-complete, T-bbs-cone-recut
- three steps of the proof on paper of bbsprop:hypdegree0 (N65 § 2). An independent referee read that proof before the wave ended: no wrong step, gaps filled (lean-gx/campaign/T-bbs-cone-recut/N65-PROOF.json).
- T-bbs-hyp-exp-disc: closed; audit minor (round 1), clean (round 2). The region without cone point, a map from the whole hyperbolic plane being given.
- T-bbs-hyp-complete: closed with a corrected title; audit minor (rounds 1 and 2, exact pairs). The planned title was false, and the planner, the referee and the master had missed it. N65 § 2, step 0 (papers/bbs/NOTES-3+1.md): « read by the charts as G • c, G ∈ SO₀(1,2) locally constant » has to mean that for each chart G is one locally constant function of t. With an element chosen separately near each t, as the title of T-bbs-hyp-complete had it, the statement is false when c stops: on HS², c goes back and forth by 1/(n + 1) with a stop at each turn, and ℓ goes to infinity (GX.HypComplete.exists_path_without_limit). The proof of N65 uses step 0 only for HS-maps on open sets, where G is determined, and its route is unchanged (exists_limit_hsMap, exists_limit_horoball).
- T-bbs-cone-recut: closed; audit minor (rounds 1 and 2, exact pairs). Title corrected: the arc is not reduced to a point.
- the row bbsprop:hypdegree0 gets a note and no Lean file: nothing of the proposition is proved yet (status « none »).
- the shared notion of HS-map is one definition (GX.HypExpDisc.IsHSMap).
- promoted: T-bbs-hyp-first-cone, T-bbs-cone-recut-circle.
- gates: lean-gx ✓, roadmap ✓, atlas ✓, restate ✓; hub red on ers-predictability, sbierski-mghd, sbierski-schwarzschild (ledger drift: /ett-programme has uncommitted work in lean-causal) and on gate-tests, which runs the same check. No commit of this wave touches them.
- commits: dc3c23a4 42c995dd 46b241dc, ledgers e421019b
- wall time: 09:53–10:52; agents in parallel: 3 closers and a referee, then auditors
- next: T-bbs-hyp-first-cone, T-bbs-cone-recut-circle, T-bbs-ds-side-structure

## 2026-12-23 11:41 · wave of 3 · T-bbs-hyp-first-cone, T-bbs-cone-recut-circle, T-bbs-ds-side-structure
- T-bbs-hyp-first-cone: closed, by a shorter route than N65 § 2; audit minor (round 1), minor (round 2, exact pairs).
- T-bbs-cone-recut-circle: closed; audit minor (rounds 1 and 2, exact pairs). Its auditor wrote the whole assembly of T-bbs-hypdegree0 as a rehearsal: it compiles with 0 sorry; a second auditor compiled it and read it against the title (AUDIT-1.json, assembly_rehearsal; AUDIT-2.json, rehearsal). It is not in the library and proves nothing of record yet.
- T-bbs-ds-side-structure: closed; audit minor (round 1, two lemmas added, read by the closer), Lean clean (round 2). The de Sitter-side structure, light-like points allowed.
- the second rounds of the first two were crossed: each auditor read the texts of the other. Each corrected the same two overlapping sentences.
- ruling proposed and not yet taken: DEC-321 (which ℝP¹-structure bbsprop:hypdegree0 is stated for; text in the AUDIT-1.json of T-bbs-ds-side-structure). Needed before a mark on that row, not before the assembly.
- the row bbsprop:hypdegree0 still has no Lean file (status « none »).
- promoted: T-bbs-hypdegree0, T-bbs-ds-side-full-turn, T-bbs-lightlike-two-sides.
- gates: lean-gx ✓, roadmap ✓, atlas ✓, restate ✓, hub: all green (make rc 0)
- commits: fb019136 ac7351c0 15ddeec8, ledgers c57d1b07
- wall time: 10:54–11:41; agents in parallel: 3
- next: T-bbs-hypdegree0, T-bbs-ds-side-full-turn, T-bbs-lightlike-two-sides

## 2026-12-23 12:58 · wave of 3 · T-bbs-hypdegree0, T-bbs-ds-side-full-turn, T-bbs-lightlike-two-sides
- T-bbs-hypdegree0: closed; audit minor (rounds 1 and 2, exact pairs applied). « Of degree 0 » for a circle without singular point; hence bbsprop:hyphyp when the closure of T has no singular point. « Hyperbolic » (l.1943) is not proved: the row is partial.
- T-bbs-ds-side-full-turn: closed; audit minor (rounds 1 and 2, exact pairs applied). Light-like points allowed on the two circles.
- T-bbs-lightlike-two-sides: closed; audit minor (rounds 1 and 2, exact pairs applied; no Lean change in round 2). « Onto » passes to the hyperbolic side in the convention of record; for the literal reading only the converse is proved.
- bbsprop:hyphyp and bbsthm:thierry are not proved: both rows stay partial.
- ruling: DEC-321 (delegated). OQ-179: evidence added, still open, the author's.
- one commit for the three targets: their edits of shared rows and docstrings were merged and audited together.
- promoted: T-bbs-hyphyp-regular-circles, T-bbs-hypdegree0-hyperbolic.
- gates: lean-gx ✓, roadmap ✓, atlas ✓, restate ✓; hub: papers-check RED on papers/ers-predictability, papers/sbierski-mghd and papers/sbierski-schwarzschild (ledger.json not what build would write). The three are leased by /ett-programme, whose Lean work moved during the gate; none is of this wave, and all other hub gates pass.
- commits: c1c571bd, ledgers ea23f5e1
- wall time: 11:42–12:58, of which about 1 h waiting for the lease of registers/DECISIONS.md or gating; agents in parallel: 3
- next: T-bbs-hyphyp-regular-circles, T-bbs-hypdegree0-hyperbolic, T-bbs-ads-general-btz

## 2026-12-23 13:37 · wave of 3 · T-bbs-hyphyp-regular-circles, T-bbs-ads-tachyon-singular, T-bbs-ads-general-btz
- T-bbs-hyphyp-regular-circles: closed; audit minor (rounds 1 and 2), clean (round 3, the ten passages of round 2). The conclusion of bbsprop:hyphyp for a circle without singular point; CompactOneManifoldInput is not needed for it. For this class of connected surfaces the conclusion of bbsthm:thierry, given the circles or the input. Both rows stay partial: neither is proved in general.
- T-bbs-ads-tachyon-singular: closed; audit minor (round 1), minor (round 2, one register sentence, exact pair applied). One sentence of evidence in OQ-187, still open, the author's.
- T-bbs-ads-general-btz: closed; audit minor (round 1), clean (round 2). The row bbsrem:open_domain_intersection_future stays partial: the metric of [BTZ] is missing.
- the later rounds were crossed: each auditor read the other's texts.
- one commit for the three targets, whose texts were merged and audited together.
- promoted: T-bbs-hyphyp-no-tachyon.
- gates: lean-gx ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: papers-check RED on papers/barbot, ers-predictability, ett, sbierski-mghd, sbierski-schwarzschild (ledger.json not what build would write), whose Lean roots /ett-programme was editing and committing during the gate; gate-tests RED for the same cause (test_no_model_in_gates runs the whole gate). None is of this wave.
- commits: 616cd0ba, ledgers ce8a1419
- wall time: 13:00–13:37; agents in parallel: 3
- next: T-bbs-hyphyp-no-tachyon, T-bbs-hypdegree0-hyperbolic; then a planning run

## 2026-12-23 14:42 · wave of 3 · T-bbs-hyphyp-no-tachyon, T-bbs-hypdegree0-hyperbolic, T-bbs-curation-debts
- T-bbs-hyphyp-no-tachyon: closed; audit minor (rounds 1 and 2, exact pairs applied). Light-like points allowed on the circles, convention of record. bbsprop:hyphyp and bbsthm:thierry stay partial.
- T-bbs-hypdegree0-hyperbolic: closed; audit minor (round 1, exact pairs applied, docstrings and ledger text only). bbsprop:hypdegree0 stays partial: for a circle through a light-like point, the existence of a hyperbolic-side pair beside a de Sitter region with a singular point that is not BTZ-like.
- T-bbs-curation-debts: closed; three readings by two auditors (major, major, minor). The first proposed bucket A for 36 or 37 rows more, the second withdrew seven of these, the third two. Closure of bbs: 29 of 68 (1 before); no new mathematics but bordgh_particle, a corollary. Held because of OQ-179: bbsdef:hs_surface_interaction_singular_line, bbsrem:cheminsing, bbsrem:positive_negative, bbsrem:positive_negative2, bbsrem:easy_construct_singular_hyperbolic.
- a judgement the author may reverse: eight rows of § 6.5 are in A although they use the Cauchy surfaces of record, stronger than the printed ones when there is a particle (DEC-269 (a)); list in lean-gx/campaign/T-bbs-curation-debts/AUDIT-3.json.
- two audit pairs on DEC-321 (d) not applied: a recorded DEC row is append-only; the progress is in the row bbsprop:hypdegree0.
- gates: lean-gx ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: papers-check RED on papers/ers-predictability, sbierski-mghd, sbierski-schwarzschild (ledger.json not what build would write), leased by /ett-programme; all other hub gates pass.
- commits: 9ea5d0fe, ledgers 442d7cfb
- wall time: 13:38–14:42; agents in parallel: 3
- next: planning run: no ready closer target of bbs

## 2026-12-23 15:00 · plan (fifty-ninth of bbs)
- roadmap-planner: N66 of papers/bbs/NOTES-3+1.md; 9 new targets, seven planned ones corrected (T-bbs-cycle-return was true but useless to its consumer; T-bbs-ds-shapes-tachyon had a wrong route; T-bbs-leaf-ends-general an instance that depended on a later target).
- bbsprop:hypdegree0: « BTZ-like » is used only by the route; the printed proposition with light-like points compiles in a probe (T-bbs-hypdegree0-lightlike).
- bbsprop:hyphyp with tachyons: a direct proof along one leaf in the convention of record, by hand (N66 § 3), not in Lean.
- promoted: T-bbs-cauchy-printed, T-bbs-misner-near, T-bbs-ads-photon-data, T-bbs-s7-particle-printed. T-bbs-ads-btz-metric waits for the archive of its source (arXiv hep-th/9204099v3).
- rulings proposed in N66 § 8, to be recorded with the targets that need them.
- next: wave of 3: T-bbs-hypdegree0-lightlike, T-bbs-tachyon-passage, T-bbs-leaf-ends-general (active)

## 2026-12-23 16:02 · wave of 3 · T-bbs-hypdegree0-lightlike, T-bbs-tachyon-passage, T-bbs-leaf-ends-general
- T-bbs-hypdegree0-lightlike: closed; two independent audits, both « mark, bucket A » (minor, minor, exact pairs applied). bbsprop:hypdegree0 is marked: closure of bbs 30 of 68.
- T-bbs-leaf-ends-general: closed; audit minor (round 1, five theorems added by the auditor), minor (round 2, crossed, exact pairs applied). « No closed extended leaf » is a hypothesis that is not printed: bbscor:Lclosed stays partial. N66 § 5 is wrong on one point: the double of a de Sitter triangle is an instance without T-bbs-tachyon-cycle-positive (hyps_dsDouble); to be said in the next planner's entry.
- T-bbs-tachyon-passage: closed; audit minor (round 1, exact pairs applied); the sign recomputed by the auditor before reading the proofs.
- ruling: DEC-322 (delegated): the hyperbolic region adjacent to C. OQ-179: one sentence of evidence, still open, the author's.
- promoted: T-bbs-cycle-return, T-bbs-ext-leaf-product.
- gates: lean-gx ✓, roadmap ✓, atlas ✓, restate ✓; hub: all green (make rc 0)
- commits: 957204dc, ledgers 8dc01aa1
- wall time: 15:01–16:02; agents in parallel: 3
- next: T-bbs-cycle-return, T-bbs-ext-leaf-product, T-bbs-cauchy-printed

## 2026-12-23 17:10 · wave of 3 · T-bbs-cauchy-printed, T-bbs-cycle-return, T-bbs-ext-leaf-product
- T-bbs-cauchy-printed: closed; two independent audits (minor, minor, exact pairs applied). bbsdef:space_like_surface_cauchy_surface and bbsdef:singular_ads_spacetime_globally go to bucket A: closure of bbs 32 of 68. The caveat on the eight rows of § 6.5 falls in the setting of § 6: the judgement noted for the author on 2026-12-23 (wave of T-bbs-curation-debts) has no object any more.
- T-bbs-cycle-return: closed; audit minor (round 1, exact pairs applied). The auditor compiled T-bbs-tachyon-cycle-positive from it (probe_cycle_positive), and the clause it lacks for T-bbs-ds-turn-tachyon when several tachyons lie on one leaf (probe_spreads): both in its AUDIT-1.json, to be audited in the consumers' files.
- T-bbs-ext-leaf-product: closed; audit minor (round 1, exact pairs applied). Two probes for its consumers in its AUDIT-1.json (probe_circle, probe_disc). bbscor:de_sitter_region_homeomorphic stays partial: « no closed continued leaf » is not printed.
- one slip: the closer of T-bbs-cauchy-printed started its last lake build beside another; the lean-gx gate rebuilt everything and is green.
- new target: T-bbs-inextensible-curves (a proof of an auditor, checked by a second one, to bring into the library).
- archived: papers/bbs/references/btz1992 (arXiv:hep-th/9204099v3), so T-bbs-ads-btz-metric can go.
- promoted: T-bbs-tachyon-cycle-positive, T-bbs-ds-side-tachyon, T-bbs-ads-btz-metric, T-bbs-inextensible-curves.
- gates: lean-gx ✓, roadmap ✓, atlas ✓, restate ✓, papers-check ✓; hub: gate-tests RED: test_no_model_in_gates runs the whole gate and met the ledger of papers/ers-predictability out of date (leased by /ett-programme); the papers-check of the same run, later, passed.
- commits: 503b0f86, ledgers b71d1a70
- wall time: 16:05–17:10; agents in parallel: 3
- next: T-bbs-tachyon-cycle-positive, T-bbs-ds-side-tachyon, T-bbs-ads-btz-metric

## 2026-12-23 17:50 · wave of 3 · T-bbs-tachyon-cycle-positive, T-bbs-ds-side-tachyon, T-bbs-ads-btz-metric
- T-bbs-ads-btz-metric: closed; two independent audits, both « mark, bucket A » (minor, minor, exact pairs applied). bbsrem:open_domain_intersection_future is marked: closure of bbs 33 of 68. The clauses on the Killing vector are in the library at the geodesic of record only; in general they are compiled in AUDIT-2.json (probe_component), and the row says so.
- T-bbs-tachyon-cycle-positive: closed; audit minor (round 1, no Lean change). The auditor corrected a false sentence of kb 1152 and of the roadmap (a return to the same point does give a closed causal curve for a chain ended at z ≠ y).
- T-bbs-ds-side-tachyon: closed; audit minor (round 1, exact pairs applied). Probes for the consumers in its AUDIT-1.json: probe_tachyon, probe_disc (the last step of T-bbs-hyphyp-tachyon).
- rulings (delegated): DEC-323, a regular point declared singular is not a singularity in § 5.2 (it marks nothing); DEC-324, « static BTZ black-hole » is read by the description in [BTZ]. OQ-179: evidence, still open.
- promoted: T-bbs-ds-turn-tachyon, T-bbs-ds-shapes-tachyon.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: papers-check RED on papers/sbierski-schwarzschild (ledger.json not what build would write; leased by /ett-programme, rebuilt since in 3b75b255), and gate-tests RED for the same cause.
- commits: 88b163f2, ledgers 49dcbb8d
- wall time: 17:12–17:50; agents in parallel: 3
- next: T-bbs-ds-turn-tachyon, T-bbs-ds-shapes-tachyon, T-bbs-misner-near

## 2026-12-23 18:36 · wave of 3 · T-bbs-ds-turn-tachyon, T-bbs-ds-shapes-tachyon, T-bbs-misner-near
- T-bbs-ds-turn-tachyon: closed in one dispatch, by a simpler proof than N66 § 3 (μ = Λ ∘ λ, a supremum in place of finiteness); audit minor (round 1, exact pairs applied): argument redone by hand first, 3000 random annuli per sign developed, no failure in the convention of record. The auditor compiled T-bbs-hyphyp-tachyon from it (probe_hyphyp in its AUDIT-1.json), to be audited in that target's file.
- T-bbs-ds-shapes-tachyon: closed; audit minor (round 1, exact pairs applied). bbscor:de_sitter_region_homeomorphic stays partial.
- T-bbs-misner-near: closed; audit minor (round 1, exact pairs applied). bbscor:Lclosed stays partial.
- ruling (delegated): DEC-325, the limit sets of a leaf. New question for the author: OQ-193, whether « CCC » at l.2044 includes a leaf closed through space-like singularities. If it does, bbscor:Lclosed and bbscor:de_sitter_region_homeomorphic need no positivity (compiled in the audits, probe_wide), and what is left of them is the cited input of DEC-295.
- two findings on the paper added to bbscor:de_sitter_region_homeomorphic (the index formula alone allows a torus; a slip of wording at l.2031), checked by the master against the TeX.
- promoted: T-bbs-hyphyp-tachyon.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: papers-check RED on papers/ett (ledger.json not what build would write; /ett-programme was editing lean-causal), and gate-tests RED (test_no_model_in_gates runs the whole gate).
- commits: 185d049d, ledgers bdd32ba6
- wall time: 17:52–18:36; agents in parallel: 3
- next: T-bbs-hyphyp-tachyon, T-bbs-s7-particle-printed, T-bbs-ads-photon-data

## 2026-12-23 19:16 · wave of 3 · T-bbs-hyphyp-tachyon, T-bbs-s7-particle-printed, T-bbs-ads-photon-data
- T-bbs-hyphyp-tachyon: closed; audit minor (round 1, exact pairs applied; the row rewritten as a whole and read by the master). In the convention of record no proof is missing for bbsprop:hyphyp; the row waits on OQ-179 only. The auditor compiled T-bbs-thierry-tachyon (probe_thierry in its AUDIT-1.json), to be audited in that target's file.
- T-bbs-s7-particle-printed: closed; two independent audits (minor, clean). bbslem:spacetime_particle_corresponding_singular goes to bucket A under DEC-326: closure of bbs 34 of 68.
- T-bbs-ads-photon-data: closed; audit minor (round 1, exact pairs applied). Findings on the wording of l.1412–1426, checked by the master against the TeX: « containing the future of c » comes from a version, commented out at l.1410–1411, with a line c₋ in the past of c.
- ruling (delegated): DEC-326.
- new target: T-bbs-compact-one-manifold, to prove the cited input of DEC-295, on which bbscor:de_sitter_region_homeomorphic, bbscor:Lclosed and bbsthm:thierry rest.
- promoted: T-bbs-thierry-tachyon, T-bbs-ads-photon-lines, T-bbs-compact-one-manifold.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: papers-check RED on papers/ett (ledger.json not what build would write; /ett-programme was editing lean-causal), and gate-tests RED (test_no_model_in_gates runs the whole gate).
- commits: 8c95803d, ledgers abc67dcb
- wall time: 18:38–19:16; agents in parallel: 3
- next: T-bbs-thierry-tachyon, T-bbs-compact-one-manifold, T-bbs-ads-photon-lines; then a planning run

## 2026-12-23 20:05 · wave of 3 · T-bbs-thierry-tachyon, T-bbs-compact-one-manifold, T-bbs-ads-photon-lines
- T-bbs-thierry-tachyon: closed; audit minor (round 1), minor (round 2, crossed, exact pairs applied). bbsthm:thierry in the convention of record, without cited input (GX.Thierry.thierry_printed), with its two corollaries. The four rows bbsthm:thierry, bbsprop:hyphyp, bbscor:Lclosed, bbscor:de_sitter_region_homeomorphic need no further proof in the convention of record; they stay partial until the author answers OQ-179 (and OQ-193 for the two corollaries, which then need no sign). OQ-176 changes only the displayed words: the two forms are proved equivalent there.
- T-bbs-compact-one-manifold: closed; audit clean (round 1); split in GX/Topology/CompactOneManifold.lean and GX/BBS/HSPhotonCircles.lean on its recommendation. The cited input of DEC-295 is a theorem. The title « without hypothesis » for the photons was false (degree 4) and is corrected.
- T-bbs-ads-photon-lines: closed; audit minor (round 1, exact pairs applied). Finding on l.1429: the two light-like lines have one sign, in either convention; joined to OQ-187.
- rulings: DEC-327 (a fact), DEC-328 (delegated: two words of the cases of bbsthm:thierry).
- new target: T-bbs-ads-photon-space (planned).
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: papers-check RED on papers/ett and papers/sbierski-schwarzschild (ledger.json not what build would write), and gate-tests RED: the nested gate, and test_programme.DualRuleCoverage.test_the_shipped_plan, on /ett-programme's own plan. All are leased by /ett-programme.
- commits: 8cc18e10, ledgers 5320ae7e
- wall time: 19:18–20:05; agents in parallel: 3
- next: planning run

## 2026-12-23 20:21 · plan (sixtieth of bbs)
- roadmap-planner: N67 of papers/bbs/NOTES-3+1.md: every row not certified, one line each, with who holds it. 34 of 68 now; seven more are within reach without an answer of the author, in about 11 dispatches; nine wait on OQ-179 alone or with OQ-176 or OQ-193.
- corrected: T-bbs-s7-surgery-key no longer waits on the 3+1 graduation; vertex rigidity is needed by no row.
- the literal reading of OQ-179: by hand, a causal sphere positive in that reading has two future hyperbolic discs (T-bbs-thierry-literal-sphere, planned; not compiled, not a fact yet).
- ruling (d) of N67 § 8 NOT taken: proving global hyperbolicity from a Cauchy surface inside lean-gx would go round the graduation of the Geroch engine, which is before the author (T-ett-geroch-engine-strict). T-bbs-s6-cauchy-sc-assembly and T-bbs-s6-cbg-causal-inputs wait, and with them bbsprop:extension2.
- promoted: T-bbs-classising-printed, T-bbs-ds-annulus-normal-form.
- next: wave of 3: T-bbs-photon-turns, T-bbs-ends-projective, T-bbs-vertex-own-futures (active)

## 2026-12-23 21:09 · wave of 3 · T-bbs-photon-turns, T-bbs-ends-projective, T-bbs-vertex-own-futures
- T-bbs-photon-turns: closed; two independent audits (minor, clean). bbsrem:case_tachyons_see_remark goes to bucket A.
- T-bbs-ends-projective: closed; two independent audits (minor, minor, exact pairs applied). bbsrem:causally_regular_hs_sphere_containing is marked, bucket A. Closure of bbs 36 of 68.
- T-bbs-vertex-own-futures: closed; audit minor (round 1, exact pairs applied), the definition of a causal curve at the vertex tested against the text.
- rulings (delegated): DEC-329, DEC-330 (it changes two points of DEC-249, itself delegated), DEC-331.
- promoted: T-bbs-ctc-own, T-bbs-big-bang-future.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, papers-check ✓; hub: gate-tests RED only: test_no_model_in_gates runs the whole gate and met a ledger out of date for a moment (a paper of /ett-programme; the papers-check of the same run passed).
- commits: efe77424, ledgers a75016bd
- wall time: 20:21–21:09; agents in parallel: 3
- next: T-bbs-classising-printed, T-bbs-ctc-own, T-bbs-ds-annulus-normal-form

## 2026-12-23 22:03 · wave of 3 · T-bbs-classising-printed, T-bbs-ctc-own, T-bbs-ds-annulus-normal-form
- T-bbs-classising-printed: closed; two independent audits (minor, minor, exact pairs applied). bbsprop:classising is marked, bucket A, one clause in a corrected form (a precision: read beside the Misner item, the printed sentence is right). The optional entry for the restatement register is not added, the finding being no refutation.
- T-bbs-ctc-own: closed; two independent audits (minor, clean). bbslem:CTC is marked, bucket A. Closure of bbs 38 of 68. Slip of an auditor, reported by them and checked by the master: a ledger command run once in the hub on unchanged sources; nothing differs from HEAD.
- T-bbs-ds-annulus-normal-form: closed; audit minor (round 1, exact pairs applied). First link of § 7; a false sentence of its REPORT on the angle of the holonomy is corrected (it is the cone angle, not twice it).
- rulings (delegated): DEC-332, DEC-333.
- promoted: T-bbs-ds-annulus-iso.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: all green (make rc 0)
- commits: 08cd3865, ledgers 734852e4
- wall time: 21:12–22:03; agents in parallel: 3
- next: T-bbs-big-bang-future, T-bbs-ds-annulus-iso, T-bbs-inextensible-curves

## 2026-12-23 22:44 · wave of 3 · T-bbs-big-bang-future, T-bbs-ds-annulus-iso, T-bbs-inextensible-curves
- T-bbs-big-bang-future: closed; two independent audits (minor, minor, exact pairs applied). bbsrem:theorem_despite_terminology_inspired is marked, bucket A, on l.2202–2204 only; two findings on wording proposed by the closer were dropped by the first audit, the printed sentence being right. Closure of bbs 39 of 68.
- T-bbs-ds-annulus-iso: closed; audit minor (round 1, exact pairs applied). The auditor compiled the whole of T-bbs-s7-surgery-key from it (rehearsal in its AUDIT-1.json), to be audited in that target's file.
- T-bbs-inextensible-curves: closed; audit minor (round 1, exact pairs applied). Two certified rows lose a caveat.
- ruling (delegated): DEC-334.
- T-ett-geroch-engine-strict is the question OQ-202, the author's; bbsprop:extension2 waits on it.
- promoted: T-bbs-s7-surgery-key, T-bbs-thierry-literal-sphere.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: papers-check RED on papers/barbot, ers-predictability, ett, sbierski-mghd, sbierski-schwarzschild (ledger.json not what build would write; /ett-programme was committing lean-causal during the gate) and gate-tests RED (the nested gate).
- commits: dd445748, ledgers e6adccb2
- wall time: 22:05–22:44; agents in parallel: 3
- next: T-bbs-s7-surgery-key, T-bbs-thierry-literal-sphere

## 2026-12-23 23:38 · wave of 2 · T-bbs-s7-surgery-key, T-bbs-thierry-literal-sphere
- T-bbs-s7-surgery-key: closed; two independent audits (minor, clean). bbslem:surgery_key is marked, bucket A. Closure of bbs 40 of 68. It builds 𝒫_θ itself, for every θ > 0.
- T-bbs-thierry-literal-sphere: closed in one dispatch; audit minor (round 1, exact pairs applied), the sign recomputed from the printed inequality before the file was opened. With l.919–921 read literally bbsthm:thierry fails on a sphere; in the convention of record it is proved. OQ-179 now says what each answer does for the four statements of § 5; it stays the author's.
- ruling (delegated): DEC-335.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: ec138cc4, ledgers 4333cbc5
- wall time: 22:46–23:38; agents in parallel: 2
- next: a planning run, to check that nothing more can be certified without the author

## 2026-12-23 23:51 · plan (sixty-first of bbs)
- roadmap-planner: N68 of papers/bbs/NOTES-3+1.md. More can be certified without the author than N67 said: bbsprop:example (one dispatch, the surgery undone without cylindrical neighbourhoods) and the two definitions on metrics (one dispatch, on tangent vectors, in lean-gx); then a route by hand, about eleven dispatches, for bbsrem:itemize_spacelike_slice_through, bbscor:hs_sphere_lemma_surgery_key_spacetime and bbsrem:defined_cauchy_surfaces_smooth.
- rulings proposed in N68 § 7, to be recorded with the targets that need them, after their audits.
- questions for the author, new ones among them: may a row that rests on a cited theorem be certified with it as a named hypothesis (three rows); may the reports on the physics literature be set aside (two rows).
- next: wave of 3: T-bbs-s7-example-surgery, T-bbs-metric-domination, T-bbs-s7-slice-push (active)

## 2026-12-24 00:40 · wave of 3 · T-bbs-metric-domination, T-bbs-s7-example-surgery, T-bbs-s7-slice-push
- T-bbs-metric-domination: closed; two independent audits (minor, minor, exact pairs applied). bbsdef:two_lorentzian_metrics_same and bbsdef:lorentzian_metric_stably_causal are marked, bucket A. Closure of bbs 42 of 68. The rows bbsthm:stabletime, bbsrem:stablecausal and bbslem:singstable keep the relational notion and say so.
- T-bbs-s7-example-surgery: partial; audit minor (round 1, exact pairs applied). The gluing, its Hausdorff property and « no interaction » are proved; the slab, the cylinders and the product S × ℝ of the printed definition of a surgery are not, so bbsprop:example is not marked. New target T-bbs-s7-example-slab; the slice through the interaction is not printed in the proposition, so its mark will need the author.
- T-bbs-s7-slice-push: closed; audit minor (round 1, exact pairs applied); no row. Its composition as planned did not work; the auditor compiled the missing lemma exists_isPushBox (717 lines), to be audited in T-bbs-s7-slice-pushoff, whose route is rewritten (three dispatches).
- ruling (delegated): DEC-336.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: a7da0685, ledgers 0d0370ae
- wall time: 23:51–00:40; agents in parallel: 3
- next: T-bbs-s7-slice-pushoff, T-bbs-s7-annulus-collar

## 2026-12-24 01:25 · wave of 2 · T-bbs-s7-annulus-collar, T-bbs-s7-slice-pushoff
- T-bbs-s7-annulus-collar: closed in one dispatch; audit minor (round 1, exact pairs applied); no row. The reading of « cylindrical » at an interaction is to be ruled with T-bbs-s7-surgery-cor.
- T-bbs-s7-slice-pushoff: closed for S₀ compact, its title now says so, slab included, in one dispatch of the three planned; audit minor (round 1, exact pairs applied); no row. New targets: T-bbs-s7-slice-pushoff-noncompact (needed for the marks of the two rows of § 7.2) and T-bbs-s7-slice-pushoff-cauchy (blocks nothing).
- closure of bbs: 42 of 68.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: NEW RED papers-check;roadmap: NEW RED papers-check: papers/barbot;roadmap: hub gate adds 2 failure(s); the red is papers/barbot/ledger/ledger.json not what build would write, lean-causal being edited by /ett-programme during the gate; no commit of this wave touches papers/barbot or lean-causal
- commits: 44787107, ledgers d11d886a
- wall time: 00:41–01:25; agents in parallel: 2
- next: T-bbs-s7-cylindrical-caps, T-bbs-s7-slice-pushoff-noncompact

## 2026-12-24 02:00 · wave of 2 · T-bbs-s7-cylindrical-caps, T-bbs-s7-slice-pushoff-noncompact
- T-bbs-s7-cylindrical-caps: closed in one dispatch; audit minor (round 1, exact pairs applied); no row.
- T-bbs-s7-slice-pushoff-noncompact: closed in one dispatch, for a slice with countably many components; audit minor (round 1, exact pairs applied); no row. Its auditor joined the two in GX/Lorentz/CylindricalBasis.lean, read by the other auditor: the first bullet of bbsrem:itemize_spacelike_slice_through is proved for these slices.
- the row stays partial: left are the retraction (second bullet), reduced by an auditor's compiled proof to the existence of two continuous systems of causal tracks, and the ruling on the readings. « For each cylindrical neighbourhood » is false by hand for S± only space-like; the target now says arbitrarily small ones.
- closure of bbs: 42 of 68.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: d2f7e301, ledgers f77949fa
- wall time: 01:26–02:00; agents in parallel: 2
- next: a planning run (one ready target only): split T-bbs-s7-surgery-cor and T-bbs-s6-cauchy-smooth; then T-bbs-s7-cylindrical-general

## 2026-12-24 02:16 · plan (sixty-second of bbs)
- roadmap-planner: N69 of papers/bbs/NOTES-3+1.md. The second bullet of bbsrem:itemize_spacelike_slice_through compiles in a probe (unaudited). bbscor:hs_sphere_lemma_surgery_key_spacetime and bbsrem:defined_cauchy_surfaces_smooth are cut in closer-sized targets.
- not taken by the master: the draft choice (a) of N69 § 2, « singular spacetime » read as « all singular lines are massive particles ». It narrows the printed statement, and l.2481 prints « singular set reduced to massive particles » where the text means it; it is the author's. An OQ row is to be written with the next merge. The three rows (the remark, the corollary, bbsrem:defined_cauchy_surfaces_smooth) stay partial until it is answered; their proofs go on.
- so nothing is known to be certifiable without the author beyond 42 of 68; with « yes » to that one question, 45.
- next: wave of 3: T-bbs-s7-cylindrical-general, T-bbs-s7-graph-replace, T-bbs-s7-radial-graph (active)

## 2026-12-24 03:05 · wave of 3 · T-bbs-s7-cylindrical-general, T-bbs-s7-graph-replace, T-bbs-s7-radial-graph
- T-bbs-s7-cylindrical-general: closed for particle structures, both bullets of bbsrem:itemize_spacelike_slice_through; audits major (hand claims on BTZ-like lines, the Lean right), then minor; exact pairs applied. The row stays partial: OQ-211, the author's (which singular lines l.3020 allows). With « massive particles only » T-bbs-s7-cylindrical-mark certifies it without more Lean.
- T-bbs-s7-graph-replace: closed, its title corrected (clauses of record over the closure of the changed set; counterexample compiled); audit minor (round 1, exact pairs applied).
- T-bbs-s7-radial-graph: closed; audits minor, clean.
- correction to the plan entry above: for bbsrem:defined_cauchy_surfaces_smooth the class is printed (l.2276-2277, « only massive particules and no interaction »), so that row does not wait on the author: 43 of 68 is within reach without an answer.
- closure of bbs: 42 of 68.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: 9f3cced5, ledgers 972b4528
- wall time: 02:17–03:05; agents in parallel: 3
- next: T-bbs-s7-slice-pushoff-cauchy, T-bbs-s7-particle-chart, T-bbs-s7-cone-value

## 2026-12-24 03:43 · wave of 3 · T-bbs-s7-slice-pushoff-cauchy, T-bbs-s7-particle-chart, T-bbs-s7-cone-value
- T-bbs-s7-slice-pushoff-cauchy: closed; audit minor (round 1, exact pairs applied); no row. Its auditor rewrote the route of T-bbs-s6-cauchy-smooth, compiled its step in one chart, and drafted the ruling for bbsrem:defined_cauchy_surfaces_smooth, to be taken with the mark.
- T-bbs-s7-particle-chart: closed, its title corrected (futures in a static diamond; read in M the clause is false, by hand); audit minor (round 1); no row.
- T-bbs-s7-cone-value: closed; audits minor, minor (lemmas added by the first auditor, read by the second); no row.
- closure of bbs: 42 of 68.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: 70eaee89, ledgers d2bf6fbc
- wall time: 03:06–03:43; agents in parallel: 3
- next: T-bbs-s6-cauchy-smooth, T-bbs-s7-slice-flat, T-bbs-s7-cone-slice

## 2026-12-24 04:38 · wave of 3 · T-bbs-s6-cauchy-smooth, T-bbs-s7-slice-flat, T-bbs-s7-cone-slice
- T-bbs-s6-cauchy-smooth: closed; bbsrem:defined_cauchy_surfaces_smooth is marked, bucket A, under DEC-337. Closure of bbs 43 of 68. Audits: the first proposed the mark with « smooth » read as C¹, the second held it (C¹ claims less than printed in a conclusion of existence); the hold was followed, the closer proved C^∞ off the lines, and both auditors then agreed (minor, minor).
- T-bbs-s7-slice-flat, T-bbs-s7-cone-slice: closed, one dispatch each; audits minor (round 1); no row. Their slices are C¹ only, as those of the remark of § 7.2: OQ-211 says so now, and T-bbs-s7-smooth-slices (on M) and T-bbs-s7-cone-slice-smooth (in e(Σ)) are to make them C^∞.
- ruling (delegated): DEC-337.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: b6abfd02, ledgers 9e7d8424
- wall time: 03:44–04:38; agents in parallel: 3
- next: T-bbs-s7-surgery-cor, T-bbs-s7-smooth-slices, T-bbs-s7-cone-slice-smooth

## 2026-12-24 05:15 · wave of 3 · T-bbs-s7-surgery-cor, T-bbs-s7-smooth-slices, T-bbs-s7-cone-slice-smooth
- T-bbs-s7-smooth-slices: closed; audit minor (round 1, exact pairs applied). Both sentences of bbsrem:itemize_spacelike_slice_through with C^∞ slices, for spacetimes with particles only, from any Cauchy surface through p, smooth or not.
- T-bbs-s7-cone-slice-smooth: closed; audit minor (round 1).
- T-bbs-s7-surgery-cor: closed for spacetimes with particles only, C^∞ slices on both sides; audit minor (round 1). « Cylindrical » at the interaction is a reading, to be ruled with the mark.
- both rows stay partial: OQ-211 (which singular lines l.3020 allows), the author's, brought up to date. With the answer (a) no proof is left; the texts of the two marks are drafted (if_oq211_a in the AUDIT-1.json of the two targets) and want a second audit.
- in the course of the wave: IsPushBox.bump_eq added to the strict library (55acbd5f). Its first rebuild failed (a second constructor), and the closers had been dispatched before the log was read; they were told to wait and nothing broken was committed.
- closure of bbs: 43 of 68.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: ac8fddc1, ledgers 0a00dd62
- wall time: 04:38–05:15; agents in parallel: 3
- next: a planning run; second opinions on the two marks that wait on OQ-211

## 2026-12-24 05:38 · plan (sixty-third of bbs) and second opinions on § 7.2
- second opinions: hold on bbsrem:itemize_spacelike_slice_through and bbscor:hs_sphere_lemma_surgery_key_spacetime, even with the answer (a) to OQ-211: the Lean asks a Cauchy surface through p, the paper prints « a spacelike slice ». OQ-211 corrected (78d2d6ec).
- roadmap-planner: N70 of papers/bbs/NOTES-3+1.md. bbsprop:extension2 compiled in a probe, without lean-causal's scaffold, so without OQ-202; bbsprop:ghtime with smooth levels and bbscor:splitting have routes by hand; sentence (2) of the remark of § 7.2 is false by hand for an acausal slice, true near S₀ if and only if S₀ → M is a homotopy equivalence.
- estimate without the author: 44 almost surely, 46 of 68 if the two routes by hand hold.
- next: wave of 3: T-bbs-s6-cauchy-reach, T-bbs-s7-acausal-slice, T-bbs-s6-time-step (active)

## 2026-12-24 06:27 · wave of 3 · T-bbs-s6-cauchy-reach, T-bbs-s7-acausal-slice, T-bbs-s6-time-step
- T-bbs-s6-cauchy-reach: closed; bbsprop:extension2 is marked, bucket A, no new ruling. Closure of bbs 44 of 68. Two independent auditors, each reading what the other had written (minor, minor, minor, A). It does not use lean-causal's Geroch engine: OQ-202 stays the author's, for ETT. Closed with it: T-bbs-s6-cbg-causal-inputs, T-bbs-s6-extension2, T-bbs-s6-cauchy-strongly-causal; dropped as superseded: T-bbs-s6-cauchy-sc-assembly.
- T-bbs-s7-acausal-slice: closed; audit minor (round 1); no row. The first sentence of the remark of § 7.2 and the corollary for a slice closed, edgeless and acausal. OQ-211 is now two questions of one word (acausal or Cauchy; massive particles only, yes or no).
- T-bbs-s6-time-step: closed; audit minor (round 1); no row. Its auditor compiled the whole of bbsprop:ghtime from it (not audited).
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: cbdab944, ledgers 8f852afd
- wall time: 05:15–06:27; agents in parallel: 3
- next: T-bbs-s6-ghtime-smooth, T-bbs-s6-lens-foliation, T-bbs-s7-slice-homotopy

## 2026-12-24 07:07 · wave of 3 · T-bbs-s6-ghtime-smooth, T-bbs-s7-slice-homotopy, T-bbs-s6-lens-foliation
- T-bbs-s6-ghtime-smooth: closed; bbsprop:ghtime is marked, bucket A, under DEC-338. Closure of bbs 45 of 68. Two independent audits (minor, minor), the second auditor read the final texts. Four remarks on the printed proof are public, all by hand; the statement is true. T-bbs-s6-ghtime dropped: its question on the levels has no object.
- T-bbs-s7-slice-homotopy: closed; audit minor (round 1); no row. OQ-211: « ACAUSAL, YES » closes both rows of § 7.2 too, the remark with its second sentence corrected.
- T-bbs-s6-lens-foliation: the closer left the lens route (its vertical lines have corners) for the flow of the printed proof, and proved the whole of bbscor:splitting; not audited, still active. Its file is in the scaffold in the same commit, by a slip of a filter in the merge script.
- ruling (delegated): DEC-338.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: 22a8f9c6, ledgers 153bd36c
- wall time: 06:28–07:07; agents in parallel: 3
- next: two audits of T-bbs-s6-lens-foliation, for the mark of bbscor:splitting

## 2026-12-24 07:26 · wave of 1 · T-bbs-s6-lens-foliation
- T-bbs-s6-lens-foliation: closed; bbscor:splitting is marked, bucket A, under DEC-339. Closure of bbs 46 of 68. Two independent audits (minor, minor), the second auditor read the Lean and the texts of the first (minor). With it T-bbs-s6-splitting-lenses and T-bbs-s6-cauchy.
- findings, by hand, public with the row: the coordinates of § 6.1 centred at all the points of a line are not a C² atlas there (both auditors, explicit charts, recomputed by the master); minus the gradient of a time function; slips.
- ruling (delegated): DEC-339.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: 4eccef50, ledgers 457db1d2
- wall time: 07:07–07:26; agents in parallel: 2
- next: a planning run on the 22 rows left

## 2026-12-24 07:43 · plan (sixty-fourth of bbs)
- roadmap-planner: N71 of papers/bbs/NOTES-3+1.md. Of the 22 open rows, 13 wait on one word of the author with no proof left, 6 on a word and proofs, 3 (§ 6.3: bbsthm:stabletime, bbsrem:stablecausal, bbslem:singstable) on proofs only, thirteen or fourteen dispatches [c]. The second sentence of bbslem:singstable is compiled in a probe.
- by hand, to be compiled (T-bbs-s6-temporal-metric): the cited input of § 6.3 is false with the time functions of DEC-259 (c), which may be constant along light-like curves; OQ-175 is to be corrected then.
- questions of N71 § 6 registered: OQ-212 to OQ-216; with OQ-179 and OQ-211 they are the whole list for the author, one word each.
- next: wave of 3: T-bbs-s7-example-slice, T-bbs-s6-time-across-lines, T-bbs-pospos-gamma-general, with T-bbs-oq179-texts (active)

## 2026-12-24 08:42 · wave of 6 · T-bbs-oq179-texts, T-bbs-oq179-bridges, T-bbs-pospos-gamma-general (with -general, -other-component, -surgery), T-bbs-s7-example-slice, T-bbs-s6-time-across-lines
- OQ-179 rewritten to be answered alone. YES certifies nine rows (46 to 55), NO one; no proof is left for either. The texts, two auditors, are in lean-gx/campaign/T-bbs-oq179-texts/FINAL.json, on_yes and on_no, rehearsed. N71's count of ten was wrong: bbsrem:cuttachyon2 and bbsrem:easy_construct_singular_hyperbolic lack Lean (T-bbs-cuttachyon2-disk, T-bbs-wbh-printed-cut); the second was called closed in the ledger, wrongly, and was not counted.
- T-bbs-pospos-*: the four closed by one file; audit minor. T-bbs-oq179-bridges: closed; audit minor.
- T-bbs-s7-example-slice: closed; audit minor. OQ-213: SLAB adds two hypotheses, not one.
- T-bbs-s6-time-across-lines: closed, smooth off the lines only; audit minor, the lemma and the example added by the auditor read by the master. The cited input GX.BEE96StableTimeIn is false for its class, by hand (a transcription of ours): T-bbs-s6-temporal-metric.
- closure of bbs: 46 of 68.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: ed2da432, ledgers 9c98c172
- wall time: 07:27–08:42; agents in parallel: 4
- next: T-bbs-s6-temporal-metric, T-bbs-cuttachyon2-disk, T-bbs-wbh-printed-cut

## 2026-12-24 09:37 · wave of 3 · T-bbs-s6-temporal-metric, T-bbs-s6-timelike-corners, T-bbs-cuttachyon2-disk
- T-bbs-s6-temporal-metric: closed; audit minor. Our hypothesis GX.BEE96StableTimeIn is false for the smooth metrics (compiled); the notions of § 6.3 are corrected by DEC-340; OQ-175 is ruled by delegation, the row asking for both halves. T-bbs-s6-wide-pasts merged into T-bbs-s6-hawking-time.
- T-bbs-s6-timelike-corners: closed; audit minor.
- T-bbs-cuttachyon2-disk: closed by the closer, being audited; not in this merge.
- ruling (delegated): DEC-340.
- closure of bbs: 46 of 68.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: a75ce397, ledgers 167a187b
- wall time: 08:42–09:37; agents in parallel: 3
- next: T-bbs-s6-hawking-time, T-bbs-s6-metric-caps, T-bbs-s6-particle-atlas

## 2026-12-24 09:57 · T-bbs-cuttachyon2-disk
- T-bbs-cuttachyon2-disk: closed in one dispatch, all four parts; audit minor. bbsrem:cuttachyon2 lacks the answer to OQ-179 only: YES now certifies ten rows (46 to 56), NO one. The texts for the answer: lean-gx/campaign/T-bbs-oq179-texts/FINAL-2.json (on_yes, on_no), rehearsed.
- closure of bbs: 46 of 68.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: e619e51e, ledgers 637f0e95
- wall time: 09:37–09:57; agents in parallel: 1
- next: T-bbs-s6-hawking-time, T-bbs-s6-metric-caps, T-bbs-s6-particle-atlas

## 2026-12-24 10:48 · wave of 3 · T-bbs-s6-hawking-time, T-bbs-s6-metric-caps, T-bbs-s6-particle-atlas
- T-bbs-s6-hawking-time: closed; audit minor.
- T-bbs-s6-metric-caps: closed, by a shorter route than N71's; audit minor. Its auditor compiled the whole of bbsthm:stabletime (not audited): T-bbs-s6-metric-time-smooth is one short dispatch.
- T-bbs-s6-particle-atlas: closed; audit minor, the lemma added by the auditor read by the master. The public finding on the coordinates of § 6.1 is now compiled.
- closure of bbs: 46 of 68.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: 41a67333, ledgers 4fe05423
- wall time: 09:58–10:48; agents in parallel: 3
- next: T-bbs-s6-metric-time-smooth, T-bbs-s6-time-smooth-lines, T-bbs-wbh-printed-cut

## 2026-12-24 11:33 · wave of 3 · T-bbs-s6-metric-time-smooth, T-bbs-s6-time-smooth-lines, T-bbs-wbh-printed-cut
- T-bbs-s6-metric-time-smooth: closed; bbsthm:stabletime is marked, bucket A, under DEC-342. Closure of bbs 47 of 68. The theorem cited from [beem] is proved. Two independent audits: the second held the row (the hypothesis « time function » asked along a wider class of curves than C¹), the first proved the missing lemma (MetricArcs), the second read it and lifted the hold.
- T-bbs-s6-time-smooth-lines: closed; audit minor, the header edits read by the master; no row. New target T-bbs-s6-splitting-smooth.
- T-bbs-wbh-printed-cut: in progress.
- ruling (delegated): DEC-342 (DEC-341 is of the ETT loop).
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: 13b3ab78, ledgers f2780bae
- wall time: 10:49–11:33; agents in parallel: 3
- next: T-bbs-s6-singular-domination, T-bbs-s6-splitting-smooth

## 2026-12-24 13:01 · wave of 4 · T-bbs-s6-stablecausal-full (with T-bbs-s6-singular-domination), T-bbs-s6-splitting-smooth, T-bbs-wbh-printed-cut
- T-bbs-s6-stablecausal-full: closed; bbsrem:stablecausal is marked, bucket A, under DEC-345, for every cone angle. Closure of bbs 48 of 68. The first version, cone angles < 2π, was held by the second auditor (class narrower than « massive »; l.2416-2418 for continuous functions) and not taken; the generalisation was proved the same day; both auditors then agreed.
- T-bbs-s6-splitting-smooth: closed; bbscor:splitting has a stronger statement of record, a diffeomorphism lines included, under DEC-344. The public finding on § 6.1 was too strong for 1/2 < α < 1 and is corrected.
- T-bbs-wbh-printed-cut: closed, the printed construction; two auditors (minor, minor). l.2242-2247 fails as printed in a limit case; the correction is asked of the author in OQ-179, not ruled. YES certifies eleven rows (48 to 59), NO one. Texts: lean-gx/campaign/T-bbs-oq179-texts/FINAL-4.json.
- rulings (delegated): DEC-344, DEC-345.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: ab30e0ff, ledgers 7ee60454
- wall time: 11:34–13:01; agents in parallel: 3
- next: T-bbs-s6-stable (active)

## 2026-12-24 13:49 · T-bbs-s6-stable
- T-bbs-s6-stable: closed; bbslem:singstable is marked, bucket A, under DEC-346, both sentences and every cone angle. Closure of bbs 49 of 68. Two independent audits, each auditor reading what the other had added (minor, minor, A, A). The five statements of § 6.3 are certified.
- finding: a gap in the printed proof, l.2436-2441, not in the lemma; found by both auditors, recomputed by the master.
- ruling (delegated): DEC-346.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: c323c9ea, ledgers 3c518a34
- wall time: 13:01–13:49; agents in parallel: 3
- next: a planning run on the 19 rows left

## 2026-12-24 14:05 · plan (sixty-fifth of bbs)
- roadmap-planner: N73 of papers/bbs/NOTES-3+1.md. The 19 open rows wait on the author's seven questions (OQ-179, OQ-211 to OQ-216), and two of them also on OQ-193, which one short proof may settle. Recommended answers: 60, 62, 63 of 67, 63 of 66, and 66 of 66 with the proofs begun now.
- not taken by the master: the corollary of § 7.2 and bbsrem:masspositive by delegation, as N73 § 2 proposes: both questions are before the author, and the first is a reading of the printed class, the second leaves out printed sentences.
- OQ-212, OQ-213, OQ-214 brought up to date (sizes; what NO would take). N70 § 5's gluing for bbsrem:uniqueness_maximal_globally_hyperbolic does not work and is replaced.
- next: T-bbs-ext-leaf-ccc, T-bbs-s7-collared-disc, T-bbs-s7-hs-triangle-double, with the texts for the answers (active)

## 2026-12-28 17:13 · wave of 6 · T-bbs-ext-leaf-ccc, T-bbs-s7-collared-disc, T-bbs-s7-pp-adjoin, T-bbs-s7-hs-triangle-double (with -sphere), T-bbs-oq211-texts, T-bbs-terminal-texts
- begun 2026-12-24, stopped by the usage limit, resumed 2026-12-28; nothing was lost.
- T-bbs-ext-leaf-ccc: closed; two audits, minor. The two corollaries of § 5.2 hold without sign when « CCC » includes the curves through space-like singular points. No label marked. Both auditors hold the reading delegable; the master does not take it yet: with the curves of the regular part only, bbscor:Lclosed fails by hand on a sphere with one tachyon, so the reading decides whether a printed corollary is true. First T-bbs-ds-shapes-regular (the other corollary under the narrower reading) and T-bbs-lclosed-tachyon-cycle (the counterexample, in Lean).
- T-bbs-s7-collared-disc: closed, audit minor; cut in two files. T-bbs-s7-pp-adjoin: closed, audit minor; the text does not say that the completed spacetime is separated, an omitted step. T-bbs-s7-hs-triangle-double and -sphere: closed, two audits (minor, clean).
- the prepared answers: a second reading found one major fault, in LOCAL for OQ-213 (« cylindrical » left out without the author being asked); held until T-bbs-s7-local-cylindrical; the other texts corrected (FINAL-2.json); four question rows made exact.
- closure of bbs 49 of 68, unchanged.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: f1d1fa3d, ledgers 2b007ca4
- wall time: 2026-12-24 14:05–14:25, 2026-12-28 16:37–17:13; agents in parallel: 5
- next: (active) T-bbs-ds-shapes-regular, T-bbs-lclosed-tachyon-cycle, T-bbs-s7-local-cylindrical

## 2026-12-28 18:40 · wave of 4 · T-bbs-ds-shapes-regular, T-bbs-lclosed-tachyon-cycle, T-bbs-s7-local-cylindrical, T-bbs-s6-collision-glue
- T-bbs-ds-shapes-regular: closed; bbscor:de_sitter_region_homeomorphic is marked, bucket A, under DEC-347 (delegated), whatever the answers to OQ-179 and OQ-193. Two audits, both A. Closure of bbs 50 of 68.
- T-bbs-lclosed-tachyon-cycle: closed, first dispatch: a torus with two tachyons; bbscor:Lclosed fails on it for the curves of the regular part and the literal sign. Two audits; the second found a false sentence in the prose (on bbslem:CTC), repaired and reconciled.
- T-bbs-s7-local-cylindrical: closed, two audits, minor. T-bbs-s6-collision-glue: closed, audit minor.
- not taken by the master: OQ-193. Both auditors hold it delegable, with different scopes; the wider reading is a stronger hypothesis than the one of record, and YES to OQ-179 closes the row without it. Its row is rewritten: it matters only if OQ-179 is answered NO. OQ-213 says what LOCAL leaves out.
- prepared answers to OQ-179: FINAL-5.json (YES: 60 of 68; NO: 51).
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: 1aa312cc, ledgers a68a0355
- wall time: 17:01–18:40; agents in parallel: 6
- next: T-bbs-s6-collision-cauchy (active)

## 2026-12-28 19:34 · T-bbs-s6-collision-cauchy
- closed, first dispatch, with the assembly of T-bbs-s6-uniqueness-remark: two globally hyperbolic extensions of one spacetime, one with an interaction, a common Cauchy surface, no common extension. Two audits, minor; both find that OQ-214 did not name the second paragraph of the remark (l.2773-2779), which is not proved: the question is rewritten. With YES the row closes at once; T-bbs-s6-uniqueness-remark waits on OQ-214.
- closure of bbs 50 of 68, unchanged. T-bbs-s7-example-slab is in progress.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: NEW RED gate-tests;roadmap: NEW RED papers-check;roadmap: NEW RED papers-check: papers/ett;roadmap: hub gate adds 3 failure(s);
- the hub red is not of this wave: the ledger of papers/ett was stale during the gate, after a commit of /ett-programme in lean-causal (9e855d07, 19:29); gate-tests fails for the same reason. Left to that loop.
- commits: f96fb4c7, ledgers 2b119c9f
- wall time: 18:41–19:34; agents in parallel: 3
- next: T-bbs-s7-example-slab (active)

## 2026-12-28 19:54 · plan (sixty-sixth of bbs)
- roadmap-planner: N74 of papers/bbs/NOTES-3+1.md. bbsprop:pp needs none of the theorems that the text cites on Ω: everything is done in the quadric; five targets and the assembly. OQ-215 as it stood had no object and is rewritten: may S and its two metrics enter by their holonomies, with four textbook properties as hypotheses? The planner holds this delegable, as a cited input; the master decides after the proofs, with a second opinion.
- bbsrem:masspositive can close without an answer once Gott's example is a theorem (T-bbs-flat-half-cone, T-bbs-gott-pair). No other of the 18 open rows can.
- T-bbs-s7-example-slab is proved, two audits in progress.
- next: T-bbs-s7-pp-domain, T-bbs-s7-pp-model, T-bbs-s7-pp-holonomy (active)

## 2026-12-28 20:29 · wave of 3 · T-bbs-s7-example-slab, T-bbs-s7-pp-domain, T-bbs-s7-pp-model
- T-bbs-s7-example-slab: closed, first dispatch. Two audits found, apart, the same missing clause (the slab a retract of the spacetime without interaction), proved by both; reconciled, then read by the other auditor, who found a wrong example of N68 § 1 in a finding of the row, replaced. OQ-213 rewritten: the row closes at once with either word.
- T-bbs-s7-pp-domain, T-bbs-s7-pp-model: closed, audits minor.
- closure of bbs 50 of 68, unchanged; all as recommended would give 65 of 66 at once, bbsprop:pp left.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: NEW RED gate-tests;roadmap: NEW RED papers-check;roadmap: NEW RED papers-check: papers/ett;roadmap: hub gate adds 3 failure(s);
- the hub red is not of this wave: the ledger of papers/ett is stale since 2a393cce (/ett-programme, 20:04), and gate-tests fails with it; that session is told.
- commits: baa65500, ledgers 658fd9ed
- wall time: 19:35–20:29; agents in parallel: 5
- next: the audits of T-bbs-s7-pp-holonomy (proved), T-bbs-s7-pp-ends

## 2026-12-28 21:33 · wave of 4 · T-bbs-s7-pp-holonomy, T-bbs-s7-pp-ends, T-bbs-s7-pp-instance, T-bbs-s7-pp-surface
- all closed, one dispatch each. bbsprop:pp is proved for a compact connected oriented surface with two hyperbolic metrics, geodesic boundary, equal boundary lengths, on one cited input (GX.HyperbolicHolonomyInput, six textbook facts), a named hypothesis; the theorems that the text cites on Ω are not used. The row is partial.
- second opinion on OQ-215: the author's, not delegated; the question is rewritten (may the row be closed on a cited theorem? OQ-150 (c) for this row). An audit found elementary proofs by hand of the six facts: T-bbs-s7-pp-convex, T-bbs-planar-three-arcs, T-bbs-s7-pp-clauses, T-bbs-s7-pp-cyclic, three to five dispatches; then the question has no object.
- T-bbs-flat-half-cone, T-bbs-gott-pair: proved, one of two audits in.
- closure of bbs 50 of 68, unchanged.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: e119518a, ledgers 4dba84b3
- wall time: 20:30–21:33; agents in parallel: 5
- next: (active) T-bbs-s7-pp-convex, T-bbs-planar-three-arcs; the Gott pair to integrate

## 2026-12-28 22:05 · T-bbs-flat-half-cone, T-bbs-gott-pair
- closed in one dispatch: a flat spacetime with exactly two massive particles, of cone angle π, and a closed time-like curve as soon as they move relative to each other. bbsrem:masspositive is marked, bucket A, under DEC-348 (delegated): two independent audits, both A and both for delegation, since OQ-212 closed this row with either answer; its reports on the physics literature are not certified. OQ-212 is narrowed to bbsrem:kind_singularity_appears_several.
- closure of bbs **51 of 68**.
- T-bbs-planar-three-arcs: proved, first dispatch, under audit.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: 8b714a7d, ledgers 2ddf4ef1
- wall time: 21:00–22:05; agents in parallel: 4
- T-bbs-s7-pp-convex and T-bbs-s7-pp-clauses: proved in one dispatch, under audit: five of the six clauses of GX.HyperbolicHolonomyInput.
- next: T-bbs-s7-pp-cyclic (active), the last clause; then bbsprop:pp has no cited input and OQ-215 no object

## 2026-12-28 22:34 · wave of 4 · T-bbs-planar-three-arcs, T-bbs-s7-pp-convex, T-bbs-s7-pp-clauses, T-bbs-s7-pp-cyclic
- all closed, in three dispatches: the six textbook facts on the holonomies of a compact hyperbolic surface with geodesic boundary are theorems, and bbsprop:pp is proved for a compact connected S with nothing cited. Four audits, minor.
- the row is not certified yet: both auditors give A and hold the reading « S compact » delegable, but « compact » is not printed, and surfaces with ends of infinite area are not excluded by the text. The master proves more instead: T-bbs-s7-pp-complete (active). OQ-215 is now only « is S compact? ».
- closure of bbs 51 of 68, unchanged.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: 0dbcb974, ledgers 46e5f01d
- wall time: 21:35–22:34; agents in parallel: 3
- next: T-bbs-s7-pp-complete (active), then the audits and the row bbsprop:pp

## 2026-12-28 23:10 · T-bbs-s7-pp-complete, T-bbs-s7-pp
- T-bbs-s7-pp-complete: closed, one dispatch: bbsprop:pp for complete surfaces, compact or not, without cusp, nothing cited. Two independent audits, both A and both for delegation; the row is marked, bucket A, under DEC-349, which rules nothing on what the author means for cusps or for « compact ». OQ-215 is closed as without object.
- closure of bbs **52 of 68**. The 16 rows left wait on OQ-179, OQ-211, OQ-212, OQ-213, OQ-214, OQ-216; with the answers recommended no proof is left.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: e9a9154a, ledgers 2a9998b4
- wall time: 22:25–23:10; agents in parallel: 2
- next: the prepared answers read once more against the hub; a planning run on what else serves BBS

## 2026-12-28 23:43 · the answers prepared as one list
- lean-gx/campaign/T-bbs-all-answers: the prepared answers to the six questions left checked against the hub of today, corrected, and put in one list with a script that takes any set of answers; rehearsed on copies: « all as recommended » gives 66 of 66, 14 rows certified and 2 out of the count. A last look at the 16 rows: 14 A, 2 terminal, no HOLD on the recommended answers. QUESTIONS.md: the six questions on one page.
- OQ-214 now says that the spacetime is not built by the surgery of § 7.
- closure of bbs 52 of 68; no proof is left for the answers recommended.
- next: a planning run

## 2026-12-28 23:57 · plan (sixty-seventh of bbs)
- roadmap-planner: N75 of papers/bbs/NOTES-3+1.md. No proof of the BBS paper waits, but three targets serve it whatever the answers: T-3p1-g0-not-onto (a space-like total momentum forms a black hole, compiled by the planner), T-bbs-s6-max-glue (towards the second paragraph of the uniqueness remark, l.2773-2779, a short route by hand), T-bbs-s7-pp-strongly-causal (« strongly causal » l.3198 proved, « convex » l.3196 refuted). btz: two rows are proved in general form in the library (T-btz-curation-general), three more by T-btz-isom-family. benzecri: eight rows proved and ruled since 2026-11-29 wait on their curation only (T-restate-held-curation): 140 to 148.
- outside BBS, the author's answers that would release the most: OQ-93 (yamabe), T-btz-scope (btz), T-gfn-appendix-scope (gfnbounds), OQ-188 (ers).
- next: (active) those three closers, and T-restate-held-curation by the master

## 2026-12-29 00:25 · T-restate-held-curation (master)
- eight rows of Benzécri's Chapter 3 marked, proved and ruled since 2026-11-29: closure of benzecri 140 → **148 of 155**. An auditor read each once more: eight A. Nine restatement entries seeded, all kept. OQ-160 names the questions of the five partial rows left. New targets: T-bz-c3-contact-nd, T-bz-c3-marks-prose, T-bbs-restate-open-retract.
- in progress: T-3p1-g0-not-onto and T-bbs-s7-pp-strongly-causal (proved, one audited), T-bbs-s6-max-glue, T-3p1-gott-black-hole.
- gates: lean-benzecri ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 786971ab

## 2026-12-29 01:09 · wave of 3 · T-3p1-g0-not-onto, T-3p1-gott-black-hole, T-bbs-s7-pp-strongly-causal
- all closed, one dispatch each, audits minor. Proposition G0 of the 3+1 notes (N5), with a two-particle instance; M of § 7.3 strongly causal (l.3198), the Ω of l.3217 not convex. No row changes: bbs 52 of 68, waiting on six answers.
- T-bbs-s6-max-glue: closed, audit minor, stays in the scaffold until T-bbs-s6-max-unique (active) has finished.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓, ledgers bbs, gx, btz ✓; hub: roadmap: hub gate no new red;
- commits: c9bcffc4, ledgers 90fa47d4
- wall time: 00:00–01:09; agents in parallel: 4
- next: T-bbs-s6-max-unique (active), T-3p1-theorem-g-outcome, T-btz-curation-general, T-btz-isom-family, T-bbs-s6-continuous-needed

## 2026-12-29 01:52 · T-btz-curation-general (master)
- btzlem:liouville and btzcor:manifold_exists_exactly_one marked: closure of btz 2 → **4 of 53**. The second by a new strict file, GX/BTZ/PointTypes.lean, for the class that l.271-273 print, wider than gx's; DEC-350 (delegated, definitional): « embeds » is « embeds as an open subset ». Two independent audits, A and A.
- T-bbs-s6-max-unique and T-bbs-s6-clause-cauchy: proved; the second paragraph of the uniqueness remark (l.2773-2779) has a complete proof, one of the last two audits in; OQ-214 will be reworded.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 50a32237

## 2026-12-29 02:11 · T-bbs-s6-max-glue, T-bbs-s6-max-unique, T-bbs-s6-clause-cauchy
- all closed, one dispatch each: the second paragraph of the uniqueness remark (l.2773-2779) is proved: with no new interaction there is a greatest globally hyperbolic extension, maximal and unique; the clause at the interactions is derived from the Cauchy surface. Five audits, minor. The row stays partial for its first paragraph; OQ-214 is reworded, YES certifies both paragraphs; the prepared answers still give 66 of 66.
- T-btz-isom-family: proved, two audits, A for the three rows; two will be marked, the third (« α ≠ 2π » to be added at l.386 of btz) becomes a question to the author. In reconciliation.
- closure: bbs 52 of 68, btz 4 of 53, benzecri 148 of 155.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 84590a80

## 2026-12-29 02:30 · T-btz-isom-family
- closed: btzprop:isom (as printed) and btzcor:morphism_two_manifolds_local marked for every angle; closure of btz 4 → **6 of 53**. DEC-351 (delegated, two definitions) settles OQ-150 (d), (e). btzcor:indeed_group_isometries is false as printed at α = 2π and proved otherwise: held, since a correction of a printed statement is the author's: OQ-220. Two audits and a third reading.
- in progress: T-bbs-s6-max-instance, T-bbs-s6-continuous-needed.
- closure: bbs 52 of 68, btz 6 of 53, benzecri 148 of 155.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 9844d955

## 2026-12-29 03:09 · T-bbs-s6-max-instance, T-bbs-s6-continuous-needed
- closed, audits minor: two extensions, each maximal for its own interactions, with no common one, for every particle structure and point; « continuous » is needed in the definition of a time function, a theorem now, an imprecision of the text.
- T-bbs-s6-max-exists: proved, first dispatch: maximal extensions exist among all the spacetimes with interactions, and there are two that are not isometric over N₀. Two audits in progress, on the row bbsrem:uniqueness_maximal_globally_hyperbolic too: OQ-214 with NO asked for this existence.
- closure: bbs 52 of 68, btz 6 of 53, benzecri 148 of 155.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 648a0a1e

## 2026-12-29 03:50 · T-bbs-s6-max-exists, T-bbs-s6-uniqueness-remark
- closed: maximal globally hyperbolic extensions exist among all the spacetimes with interactions, and there are two that are not isometric over the common part, for every particle structure and point of a particle of angle < 2π. bbsrem:uniqueness_maximal_globally_hyperbolic is marked, both paragraphs, bucket A, under DEC-352 (delegated, definitional): two independent audits, both A and both for delegation. OQ-214 is closed as without object, both answers closing the row. § 6 of the paper has no open row.
- closure of bbs **53 of 68**. Five questions left (OQ-179, 211, 212, 213, 216): all as recommended gives 66 of 66.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: e7427bcc

## 2026-12-29 04:28 · T-bbs-s7-example-every
- the master asked two independent readers whether bbsprop:example could close with the theorems of OQ-213: both said no (each theorem certifies one reading, neither the printed sentence), and both saw that the printed statement is true for every M̂, slab included. Proved in one dispatch; two audits, both A and both for delegation. bbsprop:example is marked, bucket A, under DEC-353; the row says that its part may be small, over a plane. OQ-213 is closed as without object.
- closure of bbs **54 of 68**. Four questions left (OQ-179, 211, 212, 216): all as recommended gives 66 of 66.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: d1086e30

## 2026-12-29 04:44 · plan (sixty-eighth of bbs)
- roadmap-planner: N76 of papers/bbs/NOTES-3+1.md. Of the 14 open rows of bbs one can close without an answer, bbsdef:hs_surface_interaction_singular_line (certified by both answers to OQ-179), after T-bbs-positive-relative and a second opinion. No theorem serves both answers for the others: with NO to its second question both sentences of OQ-211 are false as printed. [cpt] was read and compared for OQ-216: bbsthm:converse is out of reach, and its uniqueness needs « not only two singular points » (by hand).
- btz: two rows one step away, T-btz-isom-strong-family and T-btz-sing-submanifold; a cited theorem to remove, T-btz-countable-lines. benzecri: five rows wait on readings of OQ-160 (f) only.
- next: (active) T-bbs-positive-relative, T-btz-isom-strong-family, T-btz-sing-submanifold, T-bz-c3-contact-nd; opinions on OQ-160 (f)

## 2026-12-29 05:28 · wave of 3 · T-bbs-positive-relative, T-btz-isom-strong-family, T-btz-sing-submanifold
- bbsdef:hs_surface_interaction_singular_line marked, relative to the sign of l.896-921, which the row says first is certified nowhere: DEC-354; two severe audits, both A on that condition. OQ-179 stays open with nine rows, and cites l.1505. Closure of bbs **55 of 68**.
- btzprop:isom_strong and btzcor:manifold_smooth_manifold_singular marked for every angle: DEC-355 (definitions); two audits, A and A. Closure of btz **8 of 53**. Gaps of the printed proofs recorded.
- in progress: five rows of benzecri (OQ-160 (f)), two readers A; the final texts.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: b7298215

## 2026-12-29 05:41 · T-bz-c3-oq160-forms, T-bz-c3-contact-nd
- five rows of Benzécri's Chapter 3 marked: closure of benzecri 148 → **153 of 155**. DEC-356 (delegated) settles OQ-160 (f); for « mis en dualité » the reading is the weakest hypothesis under which Prop. 1 holds, a theorem. Two readers, five A. Left: § 3 Prop. 11 and § 6 Prop. 2, without Lean.
- closure: bbs 55 of 68, btz 8 of 53, benzecri 153 of 155.
- gates: lean-benzecri ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 8ba710b0

## 2026-12-29 06:28 · wave of 3 · T-btz-countable-lines, T-bbs-three-lines-ccc, T-bbs-s7-btzlike-no-cylinder
- T-btz-countable-lines: btz § 5.3 has no cited input for E₀, M connected; audit 1 minor. The three rows stay partial. A second reader finds that Causal.SingularComponents.exists_btzMax (lean-causal) proves them as printed, for E_{≥0}; not applied, because it rests on lean-causal's own copy of the definitions and DEC-208 names lean-gx as btz's root. T-btz-egezero-bridge added for that, in progress.
- T-bbs-three-lines-ccc: an example with a closed time-like curve, owed to the BTZ-like line alone; audit 1 minor. The row bbsrem:kind_singularity_appears_several stays open; OQ-212 completed.
- T-bbs-s7-btzlike-no-cylinder: no cylindrical neighbourhood at a BTZ-like line; first sentence of l.3035 false for acausal slices; not decided for Cauchy surfaces, the corollary by hand only; audit 1 minor. OQ-211 reworded, recommendation unchanged.
- closure: bbs 55 of 68, btz 8 of 53, unchanged. Waiting on the author: OQ-179, OQ-211, OQ-212, OQ-216, OQ-220.
- gates: lean-gx build and audit ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 597f2863 bb3554a5

## 2026-12-29 07:21 · 1 of a wave of 5 · T-btz-egezero-bridge
- T-btz-egezero-bridge: the singular (G,X)-manifolds, the models E_α and the BTZ-embeddings of lean-gx are those of lean-causal; audit 1 minor. No row closes; the three rows of btz § 5.3 wait on the bump of the Causal pin (T-gx-causal-pin-bump-glues; T-gx-causal-gluing-bump, the same work, dropped).
- in progress: the bump, T-btz-egezero-causality (audit), T-btz-e0-spear-curves, T-btz-e0-graph-complete; a second reader of btzlem:surface_causal. Six rows of btz § 2.1 are printed for E₀, so T-btz-scope does not block them: one is as printed, five need Lean.
- closure: bbs 55 of 68, btz 8 of 53, unchanged.
- gates: lean-gx build and audit ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: first run red on papers/btz only, because of a mark in a draft file of another target written while the gate ran; mark removed, papers-check run again: green, all else green
- commits: 38a7e899

## 2026-12-29 08:08 · wave of 3 and a row audit · T-btz-egezero-causality, T-btz-e0-spear-curves, T-btz-e0-graph-complete
- eight rows of btz marked: btzlem:surface_causal (DEC-357), btzprop:FZenon_injectif, btzrem:reg_GH (DEC-358), btzlem:surface_complete, btzlem:curve_extension (DEC-359), btzlem:intersect_number_compact, btzlem:intersect_number_complete, btzcor:intersect (DEC-360). Two independent audits for each, all A. Closure of btz **16 of 53**; bbs 55 of 68.
- btzlem:past_BTZ proved with reg_{>0}(c) at l.539; the symbol is the author's, OQ-221. Findings on the text: l.616-617, l.913, slips of proofs. Two entries added to btz's restatements.
- in progress: T-gx-causal-pin-bump-glues; then the three rows of § 5.3.
- waiting on the author: OQ-179, OQ-211, OQ-212, OQ-216, OQ-220, OQ-221.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: fb67d873

## 2026-12-29 08:23 · plan, and a wave of 3 started
- planning run: the 37 open rows of btz one by one (NOTES-3+1.md, N77). 29 need nothing from the author; 8 do (OQ-220, OQ-221, OQ-222, OQ-223, T-btz-headline-repr). T-btz-scope is no longer needed by any row; to be withdrawn when the curation is corrected at the next merge. bbs: no row moves without the author.
- new questions: OQ-222 (l.913, « that meet Int(S) »), OQ-223 (main theorem, s ≥ 1).
- started, new files, beside the bump, which works in a scratch copy: T-btz-egezero-definitions, T-btz-egezero-spear-definitions, T-btz-cusp-and-cap.
- gates: registers ✓, roadmap ✓, atlas ✓.

## 2026-12-29 09:34 · wave of 5 · T-btz-egezero-definitions, T-btz-egezero-spear-definitions, T-btz-cusp-and-cap, T-btz-e0-class, T-btz-hol-injective
- eight definitions of btz marked: l.323 and the five of § 5, as printed; l.611 and l.621 (DEC-361, on the author's DEC-116 (c)). Two independent audits for each, all A. Closure of btz **24 of 53**; bbs 55 of 68.
- T-btz-cusp-and-cap, T-btz-e0-class: audit 1 minor, no row. T-btz-hol-injective: the holonomy is injective for s ≥ 1 without Remark 4.19 of Barbot, and not for s = 0; two audits; OQ-223 completed.
- withdrawn: T-btz-scope (no row needs it; the rows are proved as printed) and T-btz-cauchy-regularity (l.227 asks a smooth surface on both sides, and the cap gives one).
- in progress: the audit of T-gx-causal-pin-bump-glues; then the three rows of § 5.3.
- waiting on the author: OQ-179, OQ-211, OQ-212, OQ-216, OQ-220 to OQ-223, T-btz-headline-repr.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 95cdabab

## 2026-12-29 10:28 · T-gx-causal-pin-bump-glues, T-btz-max-extension-rows
- lean-gx is on lean-causal 337f2ca4; audit 1 minor. btzthm:BTZ_ext, btzthm:maximal_btz_extension, btzthm:globally_hyperbolic_manifolds_exists marked, massive lines included, no cited input: DEC-362; three readers, all A. OQ-150 closed. Closure of btz **27 of 53**; bbs 55 of 68.
- next: T-btz-extension-causality, T-btz-egezero-cauchy-abs-max, T-btz-egezero-pgcd-ppcm, T-btz-cusp-cauchy, T-btz-egezero-extension-hausdorff.
- waiting on the author: OQ-179, OQ-211, OQ-212, OQ-216, OQ-220 to OQ-223, T-btz-headline-repr.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 6464729b

## 2026-12-29 11:01 · wave of 2 · T-btz-extension-causality, T-btz-egezero-pgcd-ppcm
- six rows of btz marked for every E_{≥0}-manifold: l.994, l.999, l.1026, l.1038; l.1341, l.1415 (DEC-363, which closes OQ-148 and OQ-149). Two independent audits for each, all A. Closure of btz **33 of 53**; bbs 55 of 68.
- docstrings of five strict files left for a quieter merge.
- in progress: T-btz-egezero-cauchy-abs-max (two audits A, a corrected form), T-btz-egezero-extension-hausdorff (audits), T-btz-egezero-add-param, T-btz-cusp-cauchy, T-btz-egezero-blunt-lemma.
- waiting on the author: OQ-179, OQ-211, OQ-212, OQ-216, OQ-220 to OQ-223, T-btz-headline-repr.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 2ed5dee9

## 2026-12-29 11:14 · wave of 2 · T-btz-egezero-extension-hausdorff, T-btz-egezero-cauchy-abs-max
- btzlem:extension_hausdorff marked, as printed; btzprop:cauchy_abs_max marked in a corrected form (DEC-364, the author's DEC-125 (e) for every angle), the finding kept. Two independent audits for each, all A. Closure of btz **35 of 53**; bbs 55 of 68.
- in progress: T-btz-egezero-add-param, T-btz-cusp-cauchy, T-btz-egezero-blunt-lemma. Opened: T-btz-common-reg-printed.
- waiting on the author: OQ-179, OQ-211, OQ-212, OQ-216, OQ-220 to OQ-223, T-btz-headline-repr.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 0c189193

## 2026-12-29 11:59 · wave of 5 · T-btz-cusp-cauchy, T-btz-egezero-add-param, T-btz-egezero-blunt-lemma, T-btz-holonomy-printed, T-btz-common-reg-printed
- four rows of btz marked: l.685 and l.693 in corrected forms (DEC-366: each natural correction of « smooth » is proved, none is chosen; OQ-143 closed), l.1153 (DEC-367, the marking), l.1274 as printed. Two independent audits for each, all A. Closure of btz **39 of 53**; bbs 55 of 68.
- T-btz-cusp-cauchy: the cusps on a smooth complete Cauchy surface, any number of BTZ lines; the definitions of l.227 are DEC-365.
- found by two readers, by hand: at l.1166 the admissible representations are two copies of the tangent bundle, one for each orientation (T-btz-headline-repr).
- in progress: T-btz-egezero-tube (audits). Started: T-btz-abs-max-e0-printed, T-btz-egezero-curve-spear.
- waiting on the author: OQ-179, OQ-211, OQ-212, OQ-216, OQ-220 to OQ-223, T-btz-headline-repr.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 5f5aa56a

## 2026-12-29 12:25 · T-btz-egezero-tube
- btzlem:tube (l.635) marked as printed for every E_{≥0}-manifold; two audits A, no DEC row. Closure of btz **40 of 53**; bbs 55 of 68. With it, disjoint, locally finite spears at the BTZ points of a Cauchy surface (GX/BTZ/EGeZeroSpearFamily.lean): « Cauchy-complete » of l.1078 and l.1566 is a theorem.
- in progress: T-btz-egezero-curve-spear (audits; the row waits on OQ-222), T-btz-abs-max-e0-printed. Started: T-btz-egezero-abs-max.
- waiting on the author: OQ-179, OQ-211, OQ-212, OQ-216, OQ-220 to OQ-223, T-btz-headline-repr.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 95474c2f

## 2026-12-29 12:59 · wave of 3, and a plan · T-btz-egezero-abs-max, T-btz-abs-max-e0-printed, T-btz-egezero-curve-spear
- btzprop:abs_max (l.1078) and btzcor:abs_max (l.1083, DEC-368) marked, two audits A for each. Closure of btz **42 of 53**; bbs 55 of 68. l.913: false as printed, true with the added words, both theorems; the row waits on OQ-222, rewritten.
- plan (lean-gx/campaign/T-btz-headline-repr/PLAN.md): a route to the surjectivity (l.1250) without the ideal triangulation, 11 steps that do not wait on the author; a Cauchy-compact instance with a BTZ line at step 7. New question OQ-224: the two spaces of the main theorem.
- in progress: T-btz-egezero-reg-complete (audits), T-btz-cauchy-spear-m0 (audit), T-btz-surj-cusp-fill, T-btz-surj-cusp-tube.
- waiting on the author: OQ-179, OQ-211, OQ-212, OQ-216, OQ-220 to OQ-224.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 220021fb

## 2026-12-29 13:21 · wave of 2 · T-btz-egezero-reg-complete, T-btz-cauchy-spear-m0
- btzprop:reg_complete (l.1566) marked as printed, two audits A, no DEC row. Closure of btz **43 of 53**; bbs 55 of 68. OQ-152 ruled (DEC-365).
- Step 1 of l.1582 for every E_{≥0}-manifold; audit 1 minor. The scaffold's BTZ/CauchySpear.lean and its sorry are retired. Left for l.1582: M₁ Cauchy-complete (the caps); the maximality and the equivalence compile as probes.
- T-btz-surj-domain-quotient: audit 1 minor, to be merged. In progress: T-btz-surj-cusp-fill, T-btz-surj-cusp-tube, T-btz-surj-kappa-surface.
- waiting on the author: OQ-179, OQ-211, OQ-212, OQ-216, OQ-220 to OQ-224.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: f91b3bea

## 2026-12-29 13:47 · wave of 4 · T-btz-surj-kappa-surface, T-btz-surj-domain-quotient, T-btz-surj-cusp-tube, T-btz-surj-cusp-fill
- steps 2 to 5 of the route to btzprop:surjective (l.1250), each audited once, minor. No row closes: btz 43 of 53, bbs 55 of 68.
- the theorem of l.1582 and its copy l.339 proved for every E_{≥0}-manifold (T-btz-cauchy-step2-surface, -step2-max, -conservation); one reader A, the other at work. T-btz-surj-peripheral (step 1): audit 1 minor. Both to be merged next.
- started: T-btz-surj-fill-cauchy (step 6), T-btz-surj-signed-count (step 8).
- waiting on the author: OQ-179, OQ-211, OQ-212, OQ-216, OQ-220 to OQ-224.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: d44021cd

## 2026-12-29 14:02 · T-btz-cauchy-step2-surface, T-btz-cauchy-step2-max, T-btz-cauchy-conservation, T-btz-surj-peripheral
- btzthm:BTZ_Cauchy-completness (l.1582) and its copy l.339 marked, for every E_{≥0}-manifold (DEC-369); two independent readers, both A. Closure of btz **45 of 53**; bbs 55 of 68.
- step 1 for l.1250: the surface group; l.1167 false as printed for the equivalence under Isom₀, theorems for s ≥ 1, a finding on btzprop:mr_mr; OQ-224 completed.
- proved, in audit: T-btz-surj-fill-cauchy (step 6), and a draft of step 7: a connected Cauchy-compact E₀-manifold with six BTZ lines. In progress: T-btz-surj-signed-count (step 8).
- waiting on the author: OQ-179, OQ-211, OQ-212, OQ-216, OQ-220 to OQ-224.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 957fa15b

## 2026-12-29 14:59 · wave of 5 · T-btz-surj-fill-cauchy, T-btz-cauchy-compact-instance, T-btz-surj-signed-count, T-btz-surj-cusp-orbits, T-btz-surj-cusp-cover
- steps 6 to 9 of the route to btzprop:surjective (l.1250); a Cauchy-compact E₀-manifold with six BTZ lines, the first in the library, for which l.1048, l.1078, l.1083 and l.1274 hold at once. Each file read by one who did not write it. No row closes: btz 45 of 53, bbs 55 of 68.
- all the c_j of an admissible representation turn in one sense, a theorem: the admissible representations are exactly two copies, OQ-224 completed.
- 27 corrections of docstrings of strict files, postponed since the morning, applied; full rebuild green.
- started: T-btz-surj-potential (step 10, compiled as a draft), T-btz-surj-construct (step 11).
- waiting on the author: OQ-179, OQ-211, OQ-212, OQ-216, OQ-220 to OQ-224.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 8c2c909d

## 2026-12-29 15:38 · wave of 3 · T-btz-surj-potential, T-btz-surj-construct, T-btz-deformation-core
- btzprop:surjective (l.1250) and the main theorem (l.1648, l.291) proved for s ≥ 1, in the form that serves the answers A and B of OQ-224; two independent audits each, no major finding. Unmarked: OQ-223 and OQ-224 are the author's. btz 45 of 53, bbs 55 of 68.
- OQ-224 states the direction convention of Lean against l.1242.
- waiting on the author: OQ-179, OQ-211, OQ-212, OQ-216, OQ-220 to OQ-224.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 713957c5

## 2026-12-29 15:50 · plan (sixty-ninth of bbs), and a wave of 3 started
- six closer targets made ready, none held by an open question; started: T-bbs-s6-static-maximal, T-bbs-photon-pair-sphere, T-bbs-ads-shift-quotients. Next: T-btz-cocompact-fuchsian, T-btz-torus-fibre, T-bbs-ads-photon-glue.
- T-btz-hol-map, T-btz-surjective, T-btz-headline: proved, blocked on the marks (OQ-223, OQ-224). T-btz-cauchy-gh-e0 and T-gx-causal-pin-bump-geroch wait on OQ-202.
- gx: five of the six open rows have no proof missing; they stay partial by DEC-27 and DEC-48, the author's.
- waiting on the author: OQ-179, OQ-202, OQ-211, OQ-212, OQ-216, OQ-220 to OQ-224.

## 2026-12-29 16:55 · wave of 3 · T-bbs-s6-static-maximal, T-bbs-photon-pair-sphere, T-bbs-ads-shift-quotients
- ℝ × S is maximal globally hyperbolic for every hyperbolic cone surface S, compact or not (GX/Lorentz/StaticMaximal.lean): the first explicit maximal AdS spacetimes; the plan had thought it false for S compact. The sphere of two photons and a black hole. The quotients for the static BTZ of mass 0 and for the Misner gluing; that the glued wedges are these quotients is not proved. One independent audit each, no major finding. No row closes: btz 45 of 53, bbs 55 of 68.
- the DEC-33 import gate stopped the first merge (a file under GX/BBS importing Causal): the file moved to GX/Lorentz; the rule is now in the agents' instructions.
- T-ett-apply-rulings: found done by /ett-programme on 2026-12-23. The prepared BBS answers follow the new texts and still apply.
- started: T-bbs-photon-pair-hole, T-bbs-ads-photon-glue, T-btz-cocompact-fuchsian. Next: T-btz-torus-fibre.
- waiting on the author: OQ-179, OQ-202, OQ-211, OQ-212, OQ-216, OQ-220 to OQ-224.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 1ec17f41

## 2026-12-29 17:37 · wave of 3 · T-bbs-photon-pair-hole, T-bbs-ads-photon-glue, T-btz-cocompact-fuchsian
- the collision of two photons with a future BTZ-like line, and its extension with the three lines, all causal in the sense of bbsdef:Hcausal, and a closed time-like curve; the glued space of the light-like lines, regular off them, for every light-like geodesic; an explicit cocompact Fuchsian group, so that for s = 0 the holonomy is not injective, without hypothesis, for its surface. Independent audits, no major finding. No row closes: btz 45 of 53, bbs 55 of 68.
- the facts of OQ-212 and OQ-223 are brought up to date; questions, answers and recommendations unchanged; the prepared answers still apply.
- started: T-bbs-ads-photon-space (with a DEC row to draft for it, the analogue of DEC-320 (a)), T-btz-torus-fibre, T-3p1-theorem-g-outcome.
- waiting on the author: OQ-179, OQ-202, OQ-211, OQ-212, OQ-216, OQ-220 to OQ-224.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 8095729a

## 2026-12-29 18:10 · wave of 3 · T-bbs-ads-photon-space, T-btz-torus-fibre, T-3p1-theorem-g-outcome
- l.1425–1428 of bbs proved: the glued space of the light-like lines is a singular AdS spacetime, c ∪ c₊ its singular set, no point of the lines regular in fact; DEC-370 (delegated, two readers) records the space and the structure. L.1429 stays with the author (OQ-179, OQ-187).
- (g, s) = (1, 1): the marked manifolds over one linear part are a plane, by the translation parts. Theorem G of the 3+1 notes, the outcome column, in the scaffold: the relation (N) is not needed for it.
- no row closes: btz 45 of 53, bbs 55 of 68. No closer target is ready: next, plan.
- waiting on the author: OQ-179, OQ-187, OQ-202, OQ-211, OQ-212, OQ-216, OQ-220 to OQ-224.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 98b45c41

## 2026-12-29 18:20 · plan (seventieth of bbs), and a wave of 3 started
- no ledger row can close without the author. Four targets ready, each a sentence of bbs § 3.7 or of the 3+1 notes with no theorem in Lean: T-bbs-ads-wedge-glue-quotient (l.1349–1355, l.1450–1453), T-bbs-ads-tachyon-spacelike-wedge (l.1262–1271), T-bbs-ads-tachyon-cut (l.1278–1293), T-3p1-theorem-g-hole (N5's table). The first two and the last are started.
- not dispatched: gx (OQ-92, OQ-105 the author's; no proof written for s ≥ 5), benzecri (Chapter 4 needs a ruling), the vertex questions (no row needs them).
- waiting on the author: OQ-179, OQ-187, OQ-202, OQ-211, OQ-212, OQ-216, OQ-220 to OQ-224.

## 2026-12-29 18:49 · wave of 3 · T-bbs-ads-wedge-glue-quotient, T-bbs-ads-tachyon-spacelike-wedge, T-3p1-theorem-g-hole
- the glued W and V are, off the lines, the static BTZ of mass 0 and the Misner quotient; the second construction of a tachyon (l.1268–1275) proved, DEC-371 (delegated, two readers); its line has the sign opposite to that of c and c₊ in each convention, a fact added to OQ-179 and OQ-187, which stay open; the holonomy at the hole is that of the circle of photons, so hyperbolic gives BTZ-like and parabolic extreme (N5's table).
- no row closes: btz 45 of 53, bbs 55 of 68.
- started: T-bbs-ads-wedge-chart (the lines of the two glued wedges), T-bbs-ads-tachyon-cut (l.1283–1298).
- waiting on the author: OQ-179, OQ-187, OQ-202, OQ-211, OQ-212, OQ-216, OQ-220 to OQ-224.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 58f7d5e8

## 2026-12-29 19:42 · wave of 2 · T-bbs-ads-wedge-chart, T-bbs-ads-tachyon-cut
- the glued V is a singular AdS spacetime with one Misner line, space-like of degree 0; the glued W has two lines, extreme BTZ-like past and future (DEC-372); the third construction of a tachyon, cut along L₁⁺ and glued back, and its criterion, right as printed when positive is read on the gluing map and reversed on the factor of ρ(γ₀), a fact added to OQ-179 (DEC-373). Both rulings delegated, two readers each; the sign derived blind by the second.
- no row closes: btz 45 of 53, bbs 55 of 68.
- started: T-bbs-ads-photon-cut (l.1443–1447, l.1276–1278), T-bbs-ads-general-line (new: the theorems of § 3.7 for every space-like c).
- waiting on the author: OQ-179, OQ-187, OQ-202, OQ-211, OQ-212, OQ-216, OQ-220 to OQ-224.
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: efeb6b23

## 2026-12-29 20:32 · wave of 2 · T-bbs-ads-general-line, T-bbs-ads-photon-cut · idle: waiting on rulings
- the glued D, V removed and V glued for every space-like c (DEC-374); the cut along a light-like half-plane of a light-like c and the insertion of V (DEC-375); both rulings delegated, two readers each. L.1443–1444 is wrong as printed: a light-like c bounds two light-like half-planes, none in its causal future; the construction holds for each. Every construction of bbs § 3.7 has a theorem but Matschull's (OQ-212).
- no row closes: btz 45 of 53, bbs 55 of 68. What is left of § 3.7 by hand (AUDIT-2 of T-bbs-ads-photon-cut, left_without_a_theorem_after_both) closes no row and is not planned.
- the loop stops here (rule 6): no row of bbs or btz moves without the author. Questions: OQ-179, OQ-187, OQ-202, OQ-211, OQ-212, OQ-216, OQ-220 to OQ-224. The answers are prepared: lean-gx/campaign/T-bbs-all-answers (bbs); the if_ lists of the campaigns T-btz-isom-family, T-btz-egezero-causality, T-btz-egezero-curve-spear, T-btz-deformation-core, T-btz-surj-construct (btz).
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: roadmap: hub gate no new red;
- commits: 67b0515e

## 2027-01-01 14:24 · the author's answers of 2027-01-01 applied
- OQ-179 YES, OQ-211 CAUCHY and YES, OQ-220, OQ-221, OQ-222, OQ-223 YES, OQ-224 A: DEC-388 to DEC-394. btz 45 → 52 of 53, the main theorem included; l.1166 stays cited. bbs 55 → 66 of 68, the classification theorem included. OQ-187 is closed by OQ-179, OQ-176 by delegation, OQ-193 as without object.
- OQ-212 and OQ-216 were put to the author and not answered: open, the two rows of bbs that are left. The sheet is lean-gx/campaign/T-bbs-all-answers/QUESTIONS.md, the edits are ready.
- two readers of the edits as applied (AUDIT-APPLIED-2027-01-01.json in T-bbs-all-answers and T-btz-deformation-core), minor; 166 passages brought up to date.
- T-bbs-restate-open-retract: done (f153bed2).
- gates: lean-gx ✓, registers ✓, roadmap ✓, atlas ✓, restate ✓; hub: gate-lectures and gate-tests red, both only by lectures/ett, the uncommitted rewrite of /ett-programme (Lean names of its private copy); nothing of this iteration.
- commits: fc8ca15c, fe0e0eb9, f153bed2

## 2027-01-02 08:45 · T-gx-singular-compare, T-gx-flat-cones · for the lecture notes lectures/particles
- T-gx-singular-compare: done. The two notions of singular manifold agree once the removable marks are forgotten; the cylinder given by one formula and the regular points of its axis. Audits minor, minor; prose edits only after the second.
- T-gx-flat-cones: done. 𝔼_α and 𝔼₀ are the cones e(𝔢(L)) of bbs at κ = 0. Audits minor, clean. Not proved: that the causal relations of the two sides agree.
- lectures/particles: plan, general introduction, Chapter 1; every numbered statement of Chapter 1 is proved in Lean. The author is asked whether the three parts and the tone are right before Chapter 2.
- gates: lean-gx ✓, roadmap ✓, lecture ✓, hub ✓ (no red)
- commits: c0155e03, 764c320f, 0e3b1175
- next: Chapter 2; open for the author: OQ-202, OQ-212, OQ-216.

## 2027-01-02 12:28 · the lecture notes lectures/particles, and the Lean they asked for
- the author, 2027-01-02: a particle has an intrinsic dimension and its history is a sheet; questions 2 and 3 are the scattering moduli space and the global deformation space. Chapters 1 to 12 are written, each read by an independent reader; Chapter 13 is being written.
- done: T-gx-leaf-codim-three, T-gx-leaf-reduction, T-gx-sheet-type, T-gx-sheet-point, T-gx-adjoin-sheets, T-gx-sector-gluing, T-gx-two-particle-table, T-gx-scatter-subsystem, -pair-angle, -submersion, -quotient, -glue, -twist, -two-two, T-gx-collision-determines-sphere, T-bbs-vertex-germ-rigidity-general, T-bbs-interaction-futures. Audits without major finding; what an auditor wrote was read by another.
- DEC-396, delegated: the local models at an interaction are suspensions of singular HS-surfaces. The scaffold file InteractionClauseOpen is deleted: its statement is false without compactness.
- audited now: T-gx-scatter-product, T-gx-scatter-pair-double.
- can wait for the next change of a low module: the strict docstrings listed in T-bbs-interaction-futures/AUDIT-1.json (4_strict_docstrings) and the pair on GTilde.lean of T-gx-scatter-quotient/AUDIT-1.json.
- for the author: OQ-202, OQ-212, OQ-216; may the Interaction modules of the scaffold (total momentum) become strict, with Chapters 7 and 8 as the way the author reads them?
- commits: f5c4d9aa, 27e468ef, fc4e1bd8, f89dca58, 51811f45

## 2027-01-02 14:28 · lectures/particles, the last theorems: T-gx-scatter-product, -pair-double, -pair-more, T-gx-momentum-decides, T-gx-flat-futures, T-gx-surgery-any-collision, T-gx-surgery-several-particles
- the thirteen chapters are written, read one by one and then in a row (lectures/particles/audit/whole-1.json). Questions 2 and 3 of the author meet in Chapter 13, and this is in Lean: for one past and one initial surface, a collision leaves a circle of universes.
- without a Lean proof: what is quoted (the tangent bundle of Teichmüller space; the step from momenta to collisions for more than two into two), the count 12g − 12 + 4s, discs of three particles or more are rigid, examples and exercises. Each is marked in the table of the notes.
- the scaffold modules on total momentum (Interaction) were not used and stay there until the author reads them.
- for the author: the story of the introduction; named particles, mirror images; the words beginning, end, page; Chapter 2 and the end of Chapter 3; the title page; three cuts; OQ-202, OQ-212, OQ-216.
