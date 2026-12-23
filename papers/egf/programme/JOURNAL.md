# EGF programme journal

One entry per `/egf-programme` iteration, newest last (format in `.claude/skills/egf-programme/SKILL.md` § 6).

## 2026-11-21 · set-up (DEC-141)
- the programme was created from the author's instruction of 2026-11-21 ("Build a team following
  the model of ETT dedicated to fully formalize and correct the EGF paper"); its charter is
  `README.md`, its rulings DEC-141
- roadmap: 20 targets seeded (`T-egf-universality` and `T-egf-families` continue here; their hub
  blocks leave with `T-egf-hub-handover`, since /atlas-team held the hub roadmap during set-up);
  corrections: 28 entries seeded from the ledger's findings (9 found, 19 proved)
- v2 working copy put under git (`~/Dropbox/ErgodicGFN arXiv/source`, first commit = camera-ready + stars)
- next: the planner alone (`T-egf-plan-wave-1`), then the wave `T-egf-adopt-dec141`,
  `T-egf-inflow-nonsingular`, `T-egf-universality`, `T-egf-repro-scaffold`

## 2026-11-21 · plan + adoption · T-egf-plan-wave-1, T-egf-adopt-dec141
- T-egf-plan-wave-1 (planner, alone by rule 2): 20 → 30 targets, 28 → 37 corrections. The Lean targets are cut to one closer each with disjoint labels (T-egf-inflow-nonsingular narrowed to theo:backward_policy; T-egf-loss now after it); new T-egf-universality-ergodic (C-29: with a finite invariant λ̂ ~ λ, ε-universality holds iff the policy is ergodic, so the mixing clause of Theorems B.1 and 3.4 can go), T-egf-mixing-criteria (C-30), T-egf-families-sphere (Bourgain–Gamburd is about SU(d), C-32), tori-minimal, sphere-dense-ergodic, spectral-gap-so3, and four correct batches; the repro targets are pinned to main.tex lines and figure files; C-29 to C-37 found
- T-egf-adopt-dec141 (master, beside the planner): 13 entries adopted under DEC-141 after reading each anchor against its corrected text (C-1, C-4, C-7, C-8, C-9, C-11 to C-16, C-19, C-27); the master wrote the missing `corrected` texts of C-4, C-14, C-15, C-16, C-19, completed C-4's anchor, and narrowed C-8's `printed` to the appendix (the planner's catch). cor:pinsker_negative_control and theo:backward_policy closed in their corrected forms (curation as T-ett-ruled-rows; docstring marks in EGF/SamplingCorollaries.lean:13 and EGF/BackwardPolicy.lean:11)
- held: C-18 (its anchor IsUniversalFamily is the printed exact definition; the ε-form is T-egf-universality), C-21, C-22, C-25 (OQ-47: the repair and the statement of B.1 presume λ̂ = λ), C-23 (a strengthening of a true statement: not a correction the standing ruling covers), C-26 (OQ-48)
- corrections: 18 found, 6 proved, 13 adopted, 0 applied, 0 reviewed
- ledger: 9/16 rows closed (bucket A), from 7
- v2: 4e74ce4 camera-ready (untouched); repro: not yet created (T-egf-repro-scaffold ready)
- gates: lean-egf ✓, corrections ✓, roadmaps ✓ (egf and hub), test_corrections + test_roadmap ✓, v2 build not needed, hub: all gates green
- commits: decb391 e2a70e3 a809fb1 6f95db0 (+ this) (hub)
- lease note: `lease.py drop` has no per-path form; dropping the ledger sub-lease released the base lease too, retaken at once
- T-egf-hub-handover not run: /atlas-team holds `roadmap` (its wave in lean-causal)
- asks: none new (OQ-47, OQ-48 stay open). For the author: C-23 (state Theorem B.1 under its weaker hypotheses in v2?) and C-29 (if T-egf-universality-ergodic proves it, the follow-up's "Universality then does need mixing", GFNCertified body/04_universality.tex, is contradicted too)
- next: wave of 5 — T-egf-inflow-nonsingular, T-egf-universality, T-egf-universality-ergodic (three closers in lean-egf), T-egf-repro-scaffold (experimenter), T-egf-hub-handover (master, when /atlas-team frees `roadmap`)

## 2026-11-21 · wave of 3 · T-egf-inflow-nonsingular, T-egf-universality, T-egf-repro-scaffold
- T-egf-inflow-nonsingular (close): F_in ≪ λ from the diffeomorphism decomposition as soon as the moves are nonsingular, on any measurable space, no inverse, no Jacobian (EGF.inflow_ac_of_map_ac, EGF.InflowAC.of_map_ac); sharp criterion, nonsingularity necessary for positive weights; f_in for σ-finite λ (needed: counterexample in AUDIT-1); main.tex:735-737 as printed with |J| = 1 for measure-preserving moves, the setting of every experiment; graduated as EGF/InflowNonsingular.lean; audit minor (fixed at graduation); C-6 proved and adopted
- T-egf-universality (close): def:universal_family and theo:universality closed in their corrected forms (EGF.IsUniversalFamilyEps, EGF.universality: ε-universality, outflows paired with π* dense in the non-negative cone); the printed "dense in L²" is unsatisfiable, the exact Definition 3.2 does not follow (Bool counterexample), the all-outflows reading is false, so the paired form is of record under the standing ruling (no OQ); graduated as EGF/UniversalFamily.lean; audit minor (fixed at graduation); C-18, C-20 adopted
- T-egf-repro-scaffold (repro): LBrunswic/egf-reproduction (private) at 06796fe; env egf (torch 2.11.0+cu128, CUDA visible); guard, six configs with their [unpinned] tables; make smoke 44 tests in 4 s, rerun by the master on node1 ✓; no GPU run yet
- master: the typos C-10 (its text now the λ-Jacobian of C-8), C-17, C-24, C-37 adopted; seven targets promoted to ready
- corrections: 12 found, 5 proved, 20 adopted, 0 applied, 0 reviewed
- ledger: 11/16 rows closed (bucket A), from 9
- v2: 4e74ce4 camera-ready (untouched); repro: 06796fe scaffold, smoke ✓
- gates: lean-egf ✓ (745 declarations, 9 modules), corrections ✓, roadmaps ✓, test_corrections + test_roadmap ✓, hub: papers-check red on papers/ett only (def:singular_spacetime: three Causal declarations not in their listed files), from /atlas-team's leased in-flight graduation (lean-causal/Causal/MaximalAEAtlasIso.lean, papers/ett); not this loop's, not reverted
- commits: c176df4 a2f6878 da18069 404b90b 59b7904 31af44f (+ this) (hub) · 06796fe (repro)
- for the planner: the experimenter's unpinned list (F_init, b and R weights, LR, lengths, batches, the RL map count, the filter split, the torus seam of raw-coordinate inputs); a possible finding: Algorithm 1's backward stop (l.400) uses δf_init/f_in where (f_init + δf_init)/f_in is expected; the squared weak-FM form (l.407) is sign-blind
- asks: none new (OQ-47, OQ-48 open; they now hold C-21, C-22, C-23, C-25 and C-26, and with them T-egf-correct-universality and T-egf-correct-defs)
- next: wave of 4 at the shared cap — T-egf-universality-ergodic, T-egf-loss (closers in lean-egf), T-egf-repro-torus-il (experimenter, the first GPU run), T-egf-correct-backward (corrector, the first v2 batch); T-egf-mixing-criteria and the hub handover when slots and /atlas-team's lease free

## 2026-11-21 · wave of 3 · T-egf-universality-ergodic, T-egf-loss, T-egf-repro-torus-il (active)
- T-egf-loss (close): Eq. (15) with the negative part controls the sampling error for b ≥ 1 + ‖dλ/dν_train‖_∞ (b > 0 is not enough); the KL decomposition of l.418 holds in the direction KL(κ ‖ κ̂/κ̂(𝒮)) and is false as printed even with both sides finite; Corollary 3.10 holds for that divergence; Algorithm 1's factors lie in (0, 1] with the corrected sign; graduated as EGF/Loss.lean; audit minor (fixed at graduation); C-2, C-3, C-5 adopted (C-5 now kind false), C-35 proved and held (OQ-84)
- T-egf-universality-ergodic (close): Theorem B.1 under ergodicity alone, for a finite invariant λ̂ ~ λ, with necessity needing no invariant measure (EGF.universal_iff_ergodic); universal non-mixing witnesses (circle translation, swap; their non-mixing is T-egf-mixing-criteria's); graduated as EGF/UniversalityErgodic.lean; audit minor (fixed at graduation); C-29 proved, held (OQ-85: a strengthening of a true theorem, not covered by the standing ruling)
- T-egf-repro-torus-il (repro): the first GPU run, still running (budget ≈ 4 GPU-hours); stays active into the next iteration
- the l.400 finding of T-egf-loss is a reading by its audit (what the backward buffer holds): OQ-83, not a correction
- the stale olean of EGF.UniversalFamily (the master's docstring edits of the last iteration, made after that iteration's lean-egf gate, comment-only) was rebuilt by this iteration's gate: green
- corrections: 7 found, 7 proved, 23 adopted, 0 applied, 0 reviewed
- ledger: 11/16 rows closed (bucket A); cor:pinsker_negative_control and theo:universality_true gain the new declarations and findings
- v2: 4e74ce4 camera-ready (untouched); repro: 06796fe (torus IL in progress)
- gates: lean-egf ✓ (988 declarations, 11 modules), corrections ✓, roadmaps ✓, registers ✓, test_corrections + test_roadmap ✓, hub: all gates green
- commits: bb7232d a664a93 9442319 1125a79 ca6f3cf afab43f (+ this) (hub)
- asks: OQ-83 (Algorithm 1's backward buffer, l.400), OQ-84 (which weak-FM term is of record, C-35), OQ-85 (adopt the strengthenings C-23, C-29 of Theorem B.1 in v2?); OQ-47, OQ-48 still open
- next: resume T-egf-repro-torus-il; top up with T-egf-families, T-egf-families-sphere, T-egf-mixing-criteria (closers) and T-egf-correct-sign (corrector, the first v2 batch) at the shared cap; T-egf-hub-handover when /atlas-team frees `roadmap`

## 2026-11-21 · wave of 4 (topped up) · T-egf-correct-sign, T-egf-correct-backward, T-egf-correct-sampling, T-egf-families; T-egf-repro-torus-il (active)
- T-egf-correct-sign (correct): C-1 to C-5 applied to v2 (abe4bc8): δf_init the negative part through Eq. (15), Corollary 3.10, Algorithm 1 and the normalization identity, the KL decomposition in its true direction; CHECK-1 minor (C-3 qualified to f_out > 0 / f_in > 0, C-5's +∞ case anchored and H(κ) assumed finite, one clause reworded; fixed by the master before the v2 commit); C-35 and OQ-83's f_init not applied
- T-egf-correct-backward (correct): C-6 to C-10 applied to v2 (e90ff4b): F_in ≪ λ derived from nonsingular moves, Appendix A's setting and the λ-Jacobian, a.e. weights with setwise uniqueness, the proof's notation and \end{proof}; CHECK-1 minor (σ-finite for finite; anchors; the Riemannian examples recorded as resting on unformalized standard facts)
- T-egf-correct-sampling (correct): C-11 to C-17 applied to v2 (256b365): TV with ½, termination proved, τ ∈ ℕ_{≥1} ∪ {∞} with the sampler's randomized stopping stated as Lean's instance, the stopping probability's version, the δF_init = 0 case, Corollary 3.9's proof, two typos; CHECK-1 major (C-13 claimed a larger class of stopping rules than Lean's sampler, C-14 a version-independence beyond the anchors, τ's range made termination vacuous): the master amended C-13 and C-14 to the Lean, one fix round, CHECK-2 minor
- T-egf-families (close): Bekka–Guivarc'h's Theorem 5 as a faithful named Prop, universality from ergodicity of the generated group, the printed Theorem 3.5 refuted by the constant model (C-31) and vacuous at d = 1; AUDIT-1 major fixed in one round (families as images of a model); AUDIT-2 still major on prose only (a false aperiodicity claim): not graduated, back to ready with the findings; committed in the scaffold (aeae8df)
- T-egf-repro-torus-il (repro): the first GPU run, still running; stays active
- master: gate-tests turned red with the register's progress (test_errata_lists_only_applied_entries assumed nothing applied): the test now checks the rule independent of the register's state (6b1c386); the hub gate run chained after the unit tests had read a stale log: rerun on its own, green
- corrections: 7 found, 7 proved, 6 adopted, 17 applied, 0 reviewed
- ledger: 11/16 rows closed (bucket A), unchanged (theo:universality_tori and theo:spectral_gap_tori wait for T-egf-families)
- v2: 256b365 EGF-C11..C17 (three batches: abe4bc8, e90ff4b, 256b365); repro: 06796fe (torus IL in progress)
- gates: corrections ✓, roadmaps ✓, test_corrections + test_roadmap ✓, v2 build ✓ (20 pages, no undefined reference), hub: all gates green
- commits: 04be17f f14b447 f3e71f6 aeae8df 9f46c26 6b1c386 (+ roadmap, this) (hub) · abe4bc8 e90ff4b 256b365 (v2)
- for the planner: new typo entries (|J| at l.229, `\delta_{Φ⁻¹(u))}` at l.773, "for any measurable X" at l.758, a stray comma under Appendix A's heading, `$\Finit$and` at l.163, (π*, f_out*) at v1 l.320 and l.846); C-30's and C-28 (a)'s aperiodicity sentences over-state; a found entry for l.400 (OQ-83); the experimenter's unpinned list
- asks: OQ-83, OQ-84, OQ-85 (new today), OQ-47, OQ-48 open
- next: T-egf-families (prose fix + third audit), T-egf-families-sphere, T-egf-mixing-criteria (closers), T-egf-correct-figures (corrector), the torus GPU run; a planning run soon for the typo entries

## 2026-11-21 · wave of 5 (topped up) · T-egf-families, T-egf-families-sphere, T-egf-mixing-criteria, T-egf-correct-figures; T-egf-repro-torus-il — stopped by the API usage limit
- T-egf-families (close): prose fix round 2 by the same closer; AUDIT-3 minor (three wordings, fixed at graduation); graduated as EGF/TorusFamilies.lean; theo:universality_tori partial (corrected form, C-28/C-31 wait for their sphere halves), theo:spectral_gap_tori a cited named Prop (Troyanov pattern)
- T-egf-mixing-criteria (close): the swap refutes l.273-274 in the gloss reading; in the operator reading l.273 lacks only the invariance of λ; the corrected criterion with exponential decay; C-29's non-mixing witnesses; OQ-47's alternative reading needs λ̂ σ-finite; AUDIT-1 minor (fixed in one round); graduated as EGF/MixingCriteria.lean; C-30 proved and adopted (its text now names λπ = λ)
- T-egf-correct-figures (correct): C-37 applied to v2 (97419c7): unique figure labels (the body's reference printed an appendix figure), Appendix E's ablations on ℝ², the two-spirals subcaption; CHECK-1 minor (the register said Appendix F)
- T-egf-families-sphere (close): closed by its closer (0 sorry; Bourgain–Gamburd as a named Prop with witnesses, the SO(2) refutation of l.830-833 (C-32), universality from ergodicity, a new l.307 finding), but its AUDIT-1 was cut off by the API usage limit: not graduated, committed in the scaffold (d0889b1), back to ready
- T-egf-repro-torus-il (repro): the experimenter ran 9 arms (15 runs) on the GPU and was cut off by the limit before its report; the master committed the collected results as partial and pushed (LBrunswic/egf-reproduction 6485f1a); back to ready
- the API usage limit (weekly; resets 2026-11-27 09:00 UTC) stopped both running agents: no agent can be dispatched before then, so the loop stops here
- corrections: 6 found, 7 proved, 6 adopted, 18 applied, 0 reviewed
- ledger: 11/16 rows closed (bucket A); theo:universality_tori partial (B), theo:spectral_gap_tori cited (C)
- v2: 97419c7 EGF-C37 (four batches: abe4bc8, e90ff4b, 256b365, 97419c7); repro: 6485f1a (torus IL partial)
- gates: lean-egf ✓ (1230 declarations, 13 modules), corrections ✓, roadmaps ✓, test_corrections + test_roadmap ✓, v2 build ✓, hub: all gates green
- commits: adca9aa b529fb3 f402610 06bf337 d0889b1 77054e8 ed5f89c (+ this) (hub) · 97419c7 (v2) · 6485f1a (repro)
- for the planner (first thing after the reset): split T-egf-correct-universality into the adopted entries (C-18, C-19, C-20, C-24) and those on OQ-47/OQ-85 (C-21, C-22, C-23, C-25), and T-egf-correct-defs (C-27 adopted, C-26 on OQ-48); a batch for C-30 (adopted); new typo entries (|J| at l.229, l.758, l.773, a stray comma, `$\Finit$and` at l.163, (π*, f_out*) at v1 l.320 and l.846, the two-spirals main caption, the depth-ablation caption, "lest stable", "2 hidden layer", "2spirals", "ie"); a found entry for l.400 (OQ-83); C-28 (a)'s aperiodicity wording; the reproduction config that copied "Appendix F"; kb entries proposed by the torus, sphere and mixing closers (in their REPORT.json) not yet written
- asks: OQ-83, OQ-84, OQ-85, OQ-47, OQ-48 open; the four v2 commits are ready for the author's review (git diff camera-ready..HEAD in ~/Dropbox/ErgodicGFN arXiv/source)
- next (after 2026-11-27 09:00 UTC): re-audit T-egf-families-sphere and graduate it; resume T-egf-repro-torus-il's report; a planning run; T-egf-hub-handover when /atlas-team frees `roadmap`

## 2026-11-22 · the author's rulings (no wave: agents unavailable until 2026-11-27 09:00 UTC)
- asked in the session at the author's request ("Raise OQ here"); recorded as DEC-142 to DEC-146, OQ-83, OQ-84, OQ-85, OQ-47, OQ-48 set RULED
- DEC-142 (OQ-83): reversed-sampler paths; l.400 corrected to (1 + (f_init + δf_init)/f_in)⁻¹ — needs a new corrections entry (anchor EGF.reverse_cont_ae_eq_backwardFactor)
- DEC-143 (OQ-84): Eq. (15)'s form everywhere — C-35 (proved) becomes adoptable
- DEC-144 (OQ-85): B.1 and 3.4 restated under ergodicity — C-29 (proved) becomes adoptable; C-23 (weaker mixing) superseded; the proof of B.1 in v2 must follow the ergodic route, which C-21 and C-22 (repairs of the printed proof) bear on: for the planner
- DEC-145 (OQ-47): the L²(λ) reading — C-21, C-22, C-25 no longer wait on a reading (check each against DEC-144)
- DEC-146 (OQ-48): def:egf with measure ergodicity of the generated group — T-egf-def-egf moved blocked → planned for re-scoping; C-26 to be re-written
- next (after the reset): adoption under DEC-142 to DEC-146 (master), then a planning run: the batches T-egf-correct-universality, -ergodicity, -defs re-cut to the rulings, a new entry and batch for l.400, T-egf-def-egf re-scoped

## 2026-11-22 · master only (adoption; agents unavailable until 2026-11-27 09:00 UTC)
- adoption under the new rulings: C-35 (DEC-143), C-29 (DEC-144; its anchors now include the non-mixing witnesses), C-25 (DEC-145; corrected text written by the master: Definition 3.3 names λ)
- held for the planner: C-21, C-22 (repairs of the printed B.1 route, which DEC-144 replaces), C-23 (superseded by C-29), C-26 (def:egf, DEC-146: measure ergodicity, not yet in Lean), and a new entry for l.400 (DEC-142)
- curation: theo:universality_true, def:summably_mixing, def:egf cite the rulings
- corrections: 6 found, 4 proved, 9 adopted, 18 applied, 0 reviewed
- ledger: 11/16 rows closed (bucket A)
- gates: corrections ✓, roadmaps ✓, registers ✓, tests ✓, hub: all gates green
- idle otherwise: every remaining target needs an agent (closer, auditor, corrector, checker, planner, experimenter), and none can run before the usage limit resets; the loop stops
- next (after the reset): a planning run (re-cut the universality, ergodicity and defs batches to DEC-142 to DEC-146; the l.400 entry; T-egf-def-egf), the re-audit of T-egf-families-sphere, the torus repro report

## 2026-11-22 12:04 · wave of 3 · T-egf-hub-handover, T-egf-families-sphere, T-egf-repro-torus-il
- agents run again this session; the usage limit noted on 2026-11-21 did not block dispatch
- T-egf-hub-handover (master): the hub roadmap's T-egf-families and T-egf-universality blocks removed (they live here); OQ-50 RULED (DEC-141); hub roadmap and registers checks green
- T-egf-families-sphere (close, resumed at the audit): AUDIT-1 minor (four points: SCOPE's import sentence, the anonymous SU(d) instances, C-32's unanchored d = 3 sentence, the l.307 quote), fixed at graduation by the master (instances named, sentence and quote fixed; the interrupted audit's probes removed); graduated as EGF/SphereFamilies.lean; theo:universality_sphere partial (B), theo:spectral_gap_sphere a cited named Prop (C); BourgainGamburdTheorem1 checked against the PDF of arXiv:1108.6264v1
- corrections: C-31 proved on both halves and adopted under DEC-141; C-28 stays found (the cat-map form is T-egf-tori-minimal, the density form for d ≥ 2 is T-egf-sphere-dense-ergodic), with the new l.307 finding (density omitted, EGF.not_universality_sphere_identity) recorded on it for its batch; C-32 stays found (its d = 3 sentence waits on T-egf-spectral-gap-so3, or on a text quoting it as cited)
- T-egf-repro-torus-il (repro, resumed at the report): REPORT.md written (325e7a6, pushed, private), 10 arms × 3 seeds, a DDPM 3x32 baseline, exact TV/KL on T², the App. D filter scan. Checkerboard 4x128 reproduced only with a periodic input encoding the paper does not state; the 3x32 star and two spirals of Fig. toyimg not reproduced; the advantage over DDPM reversed at 3x32; the printed sign does not train; only Eq. (15)'s form (C-35) keeps δ near zero; Corollary 3.10's bound vacuous. Checked: the result files exist, make smoke passes, every entry point calls scripts/guard.py. Flags: three short CPU trial runs overlapped a GPU job (one-job rule); tests/test_guard.py's import-order check narrowed to scripts importing egf_repro
- corrections: 5 found, 4 proved, 10 adopted, 18 applied, 0 reviewed
- ledger: 11/16 rows closed (bucket A); B 3, C 2 (every row now curated)
- v2: 97419c7 EGF-C37 (unchanged this wave); repro: 325e7a6 torus IL report
- gates: lean-egf ✓ (1510 declarations, 14 modules), corrections ✓, roadmaps ✓, test_corrections + test_roadmap ✓, v2 unchanged, hub: all gates green
- commits: 8ac31ca 95a2e50 ccff08b 0766cd6 58ceab9 2dfc692 (+ this) (hub) · none (v2) · f6020b2 27733af 325e7a6 (repro)
- asks: none open for EGF; the four v2 commits still await the author's review (git diff camera-ready..HEAD in ~/Dropbox/ErgodicGFN arXiv/source)
- next: `wave` gives T-egf-repro-rl alone (only experimenters are ready, one at a time); a planning run follows once fewer than two are ready: re-cut the universality, ergodicity, defs and families batches to DEC-142 to DEC-146 and C-31's adoption, the l.400 entry (DEC-142), C-26 re-written (DEC-146), T-egf-def-egf re-scoped, the closers T-egf-tori-minimal and T-egf-sphere-dense-ergodic made ready

## 2026-11-22 17:30 · wave of 1 · T-egf-repro-rl
- T-egf-repro-rl (repro): reproduced in LBrunswic/egf-reproduction 811da29 (pushed, private; REPORT.md generated from the CSVs): 48 runs (4 losses × the two move readings of C-34 × raw and periodic encodings × 3 seeds, the pre-registered values) and two 100000-step checks, about 5.1 GPU-hours. The stability claim reproduces qualitatively (L^div without R blows up, L^stable_2 stays bounded, R holds both down), and so does the density panel; the curve magnitudes do not (the stable flow 42-493× smaller, E τ of the blown-up flow ≥ 1.8e4 against 245, the regularized curves, the start near 20-35). Finding for T-egf-repro-report: the paper's regularized stable curve (F_out(S) ≈ 0.13, E τ ≈ 4.9) is not a flow-matching flow if F_init is uniform of mass 1 (F_out(S) ≥ 1/2 and E τ ≤ F_out(S) + 1); F_init is not stated. Deviations disclosed: the evaluation sampler's cap raised from 200 to 20000 steps before any run; the periodic encoding and the long-horizon check added. Checked: the result files exist, make smoke passes, every run went through scripts/guard.py, no job overlapped a GPU run
- master: the hub gate first failed on papers-check (egf): the ledger of ccff08b stamped lean-egf at d0889b1 because it was built before the graduation commit 95a2e50; rebuilt and committed (5cf78d5, stamp only). From now on the ledger is rebuilt after the target's commit, as § 5 orders
- corrections: 5 found, 4 proved, 10 adopted, 18 applied, 0 reviewed (unchanged)
- ledger: 11/16 rows closed (bucket A)
- v2: 97419c7 EGF-C37 (unchanged); repro: 811da29 RL checkerboard
- gates: corrections ✓, roadmaps ✓, test_corrections + test_roadmap ✓, lean-egf untouched, v2 unchanged, hub: all gates green (after 5cf78d5)
- commits: 5cf78d5 291aaa3 951502e (+ this) (hub) · none (v2) · a69083b 544794e 6ed2f65 811da29 (repro)
- asks: none open for EGF; the v2 commits still await the author's review
- next: `wave` gives T-egf-repro-sphere alone; after it fewer than two targets are ready and the planning run follows (the batches re-cut to DEC-142 to DEC-146 and C-31's adoption, the l.400 entry, C-26, T-egf-def-egf, the closers T-egf-tori-minimal and T-egf-sphere-dense-ergodic, the RL finding for the experiments batch)

## 2026-11-22 18:03 · planning run (rule 2: one target ready)
- correction to the 17:30 entry: with only T-egf-repro-sphere ready, rule 2 (plan) applied before rule 3, so this iteration planned instead of dispatching the sphere reproduction
- egf-planner: the batches re-cut to DEC-142 to DEC-146 (e0e11df). Ready now: closers T-egf-tori-minimal, T-egf-sphere-dense-ergodic, T-egf-def-egf (re-scoped to DEC-146); correctors T-egf-correct-universality, -algorithm (C-35, C-38), -typos (C-40 to C-43), -captions (C-44, C-45, C-47), -spelling (C-48); experimenters T-egf-repro-sphere, -ablations; master T-egf-kb-families, T-egf-corrections-superseded. Planned: -ergodicity (after -universality), -defs (after T-egf-def-egf), -families, -experiments, -repro-report, the SO(3) stretch, the v2 package
- corrections: 17 found, 4 proved, 10 adopted, 18 applied, 0 reviewed (49 entries; new C-38 to C-49)
- master actions owed before the batches they feed (the planner's list): C-35's batch to T-egf-correct-algorithm; C-38 proved and adopted (DEC-142); C-39 and C-21 adopted (DEC-144) and C-29's series sentence amended to the λ-invariant form, before -ergodicity; C-22, C-23 (and C-24, which C-39 replaces) to superseded once T-egf-corrections-superseded lands; C-26 after T-egf-def-egf; C-32 and C-33 adopted (DEC-141); the typo entries C-40 to C-45, C-47, C-48 proved and adopted (DEC-141); register hygiene (C-27's line, C-37's 'Appendix F', C-30's aperiodicity wording)
- genuine readings: none. Facts only the author can supply, wanted before the experiments batch: l.440's move count (12 or 20; the RL conclusions do not depend on it); whether Table nll's EGF row is filtered, and with what floor; whether the depth ablation (l.1003) is on R² (C-46 waits on this); optionally F_init and the weight of R in the RL experiment
- gates: corrections ✓, roadmaps ✓, test_corrections + test_roadmap ✓ (nothing else changed)
- commits: e0e11df (+ this) (hub)
- next: adoption by the master (the list above), then a wave of closers (tori-minimal, sphere-dense-ergodic, def-egf), one corrector (-universality first, or -algorithm), one experimenter (repro-sphere), the master's kb target

## 2026-11-22 18:54 · wave of 6 · T-egf-kb-families, T-egf-corrections-superseded, T-egf-correct-universality, T-egf-tori-minimal, T-egf-sphere-dense-ergodic, T-egf-def-egf
- rulings: the author's DEC-147 to DEC-206 (d1c40af) touch EGF only through DEC-187 (the spectral-gap theorems as named Props: what T-egf-families and -sphere did) and DEC-157 (OQ-1: absorb GFNBoundsLean in-tree; until the absorption lands, lean-egf keeps porting by copying); no egf target moved
- adoption (master): C-38 (DEC-142), C-39 (DEC-144, DEC-141); C-35's batch to T-egf-correct-algorithm; C-24 held out of the universality batch; C-21's batch to -ergodicity, C-22 and C-23 out of any batch
- T-egf-kb-families (master): kb 0020-0025 written from the three closers' proposals (bf20b2a)
- T-egf-corrections-superseded (master): `superseded_by` in tools/corrections.py (rules, closed(), errata, status), five breakages, two tests; C-22, C-23, C-24 superseded; ROOT resolved with realpath (through the ~/LeanArticles symlink the fixture's unbroken copy failed, so the fixture proved nothing); selftest: every gate bites (37e8781)
- T-egf-correct-universality (correct): C-18, C-19, C-20, C-25 applied (v2 a1ddcb0); CHECK-1 major (the Expressivity sentence, v1 l.238, still claimed exact flow matching; no entry covered it), the master extended C-18 to l.238 (ε and probability, qualified by Theorem 3.4's richness), one fix round, CHECK-2 minor (C-18's added_hypotheses, fixed in the register)
- T-egf-tori-minimal (close): AUDIT-1 minor (six wordings: the 'minimal four' finding reworded, the l.149 finding qualified by C-29, docstring quotes and tags, the 'printed theorem is false' citation), graduated as EGF/ToriMinimal.lean; the stretch landed (every SL_d(ℤ), d ≥ 2)
- T-egf-sphere-dense-ergodic (close): AUDIT-1 minor (the d ≥ 1 reading tagged, the witness's entries), graduated as EGF/SphereDense.lean; universality from density in SO(d+1) for every d ≥ 1, rational dense generators on 𝕊²
- T-egf-def-egf (close): AUDIT-1 minor (one REPORT sentence inverted), graduated as EGF/DefEGF.lean; def:egf marked in DEC-146's form (EGF.IsEGFErgodic); the auditor judges the nonsingular field an honest abstraction and the design settled by DEC-146, not a reading
- corrections: 11 found, 3 proved, 13 adopted, 22 applied, 0 reviewed; 3 superseded (C-26 under DEC-146; C-28 under DEC-141, DEC-144, DEC-187, with d ≥ 1 for spheres; C-32 and C-49 under DEC-141; C-33 under DEC-141)
- ledger: 12/16 rows closed (bucket A; def:egf closed); theo:universality_tori and theo:universality_sphere partial (B): corrected forms of record and proved, no strict module marks them yet
- v2: a1ddcb0 EGF-C18,C19,C20,C25; repro: 811da29 (unchanged)
- gates: lean-egf ✓ (1827 declarations, 17 modules), corrections ✓ (fixture ✓), roadmaps ✓, test_corrections + test_roadmap ✓, selftest ✓, v2 build ✓; hub: papers-check red on papers/ett, barbot, ers-predictability, sbierski-mghd (stale ledgers after the ETT loop's lean-causal commits 3999b32, 65646df; its wave, not reverted) and so gate-tests (test_no_model_in_gates runs the whole gate); egf's own red (def:egf's IsGroupErgodic outside its listed files) fixed in f599124
- commits: bf20b2a 37e8781 da524d6 0f51317 f7db95a 91479a6 ffa1ad7 f599124 fa7e506 1a3d4f8 (+ this) (hub) · a1ddcb0 (v2)
- asks: none open; the five v2 batches await the author's review (git diff camera-ready..HEAD)
- for the planner: an audited step marking theo:universality_tori and theo:universality_sphere in their corrected forms of record (C-28, C-31, C-49 adopted); T-egf-correct-defs (C-26, C-27 adopted) and -families (C-28, C-31, C-32, C-33, C-49 adopted) can be made ready (-families after -ergodicity, per its dependency); -ergodicity after this batch: C-21 (anchors, basis, added hypotheses) and C-29's series sentence to the λ-invariant form before it runs; new entries: v2 l.693 cites 'the proof of Theorem 3.4' (B.1's is meant; ergodicity batch), the typo 'a family of generative flow family' (l.250), the pair order (f_out*, π*) vs (π*, f_out*); kb proposals of the three new REPORTs (tori 5, sphere-dense 4, def-egf 5); the tori auditor's optional universality_tori_one_of_mem; the def-egf auditor's optional full-support witness (the cat map) for the converse direction
- next: `wave` gives T-egf-correct-algorithm (C-35, C-38) and T-egf-repro-sphere

## 2026-11-22 19:14 · wave of 2 · T-egf-correct-algorithm; T-egf-repro-sphere (continues)
- adoption (master): C-21 (DEC-141, DEC-144; anchored on the λ-invariant mixing criteria); C-29's series sentence narrowed to 'when λ itself is invariant' (the only case with a convergent series; the theorem DEC-144 rules is unchanged); T-egf-correct-ergodicity (C-21, C-29, C-30, C-39) and -defs (C-26, C-27) made ready, every entry adopted and the dependencies done (9f631d2)
- T-egf-correct-algorithm (correct): C-35, C-38 applied (v2 487763f); CHECK-1 minor (no fix round): the backward factor written with f̂_init, defined in the buffer sentence just above (the literal form widened an overfull box to 46pt; the checker confirms the meaning); register updated to the applied text
- T-egf-repro-sphere (repro): running on the GPU; stays active, resumed by the next iteration
- corrections: 11 found, 2 proved, 12 adopted, 24 applied, 0 reviewed; 3 superseded
- ledger: 12/16 rows closed (bucket A), unchanged
- v2: 487763f EGF-C35,C38 (six batches since camera-ready); repro: 811da29 (sphere in progress)
- gates: corrections ✓, roadmaps ✓, v2 build ✓ (no undefined reference after the final pass); lean-egf untouched
- commits: 9f631d2 52e756d (+ the roadmap status and this) (hub) · 487763f (v2)
- for the planner (CHECK-1 of the algorithm batch): l.386's 'b > 0' against the control's b condition (an optional C-35 round 2), which ν_train the b condition refers to and the estimator's missing sum over trajectories (a typo entry), the bound the b condition buys (an optional strengthening), and a found entry for the experiments batch: which loss form, b placement and backward factor the reported runs used (facts from T-egf-repro-report)
- next: resume T-egf-repro-sphere and top up: `wave` gives the next corrector (T-egf-correct-ergodicity)

## 2026-11-22 21:00 · wave of 2 (topped up) · T-egf-correct-ergodicity; T-egf-repro-sphere (continues)
- rulings: DEC-207 (the hub's public mirror LBrunswic/MathAtlas) concerns the hub, not v2 or the reproduction repository, which stay private; no egf target moved
- T-egf-correct-ergodicity (correct): C-29, C-39, C-21, C-30 applied (v2 0ff8347). CHECK-1 major: C-21's remark claimed the lifted partial sums work for L² densities (false for unbounded ones: the resampling kernel and F_term = (3/4)x^{-1/4}λ); the lead-in to Theorem 3.4 (l.261) and the Cesàro contrast (l.271) still announced the old hypothesis; the Discussion (l.664) described the replaced proof. The master extended C-21 (bounded densities, general ones after truncation), C-29 (l.261, l.271) and C-39 (l.664) in the register and dropped the unchecked Conze citation as C-30's adopted text does (main.bbl regenerated); one fix round; CHECK-2 minor. v2 is now 21 pages (the main body still ends on page 9)
- T-egf-correct-families made ready (C-28, C-31, C-32, C-33, C-49 adopted; its last dependency was -ergodicity)
- T-egf-repro-sphere (repro): still running (code at 4d5b197: the DEC-142 backward factor, the four NLL scorings, the main queue)
- corrections: 11 found, 2 proved, 8 adopted, 28 applied, 0 reviewed; 3 superseded
- ledger: 12/16 rows closed (bucket A), unchanged
- v2: 0ff8347 EGF-C29,C39,C21,C30 (seven batches since camera-ready); repro: 4d5b197 (sphere in progress)
- gates: corrections ✓, roadmaps ✓, v2 build ✓ (also from the tracked main.bbl alone); lean-egf untouched
- commits: 6064e77 cf0f61c (+ this) (hub) · 0ff8347 (v2)
- for the planner (CHECK-1/2): l.697-698's motivation and 'two transformations are sufficient' against the 'four' of l.149, l.306, l.321; l.702's spectral-gap sentence (C-30's criterion without λ invariant; 'spectral gap' no longer defined); a definition of a kernel's ergodicity (Walters' invariant sets); π*(x,A) against π*(s→Y); the visible equation-counter gap (39)→(46); l.701's 'summably mixing' against the remark's λ̂ = λ
- next: resume T-egf-repro-sphere and top up with the next corrector (`wave`: -defs or -families)

## 2026-11-22 20:35 · wave of 2 (topped up) · T-egf-correct-defs; T-egf-repro-sphere (continues)
- T-egf-correct-defs (correct): C-27, C-26 applied (v2 1fbdb0f): Definition 3.1 with a measurable policy summing to 1 and the generated group ergodic for λ (DEC-146); CHECK-1 minor, no fix round; register: C-27's printed line, its anchors without the topological EGF.IsEGF
- T-egf-repro-sphere (repro): still running
- corrections: 11 found, 2 proved, 6 adopted, 30 applied, 0 reviewed; 3 superseded
- v2: 1fbdb0f EGF-C27,C26 (eight batches since camera-ready)
- gates: corrections ✓, roadmaps ✓, v2 build ✓
- commits: f025740 5f52f56 (+ this) (hub) · 1fbdb0f (v2)
- for the planner (CHECK-1 of -defs): Appendix A's restatement of the definition (v1 l.731: without the two clauses, nonsingular one way); the Expressivity sentence's 'Ergodicity' (group vs kernel); kernel ergodicity undefined in v2 while zero weights are allowed (read in Definition 3.1's sense Theorem 3.4 fails: the identity move with weight 1); l.319's 'a continuous family of EGFs'; the 'ergodic measures ξ' of l.142, l.216
- next: top up with T-egf-correct-families

## 2026-11-22 21:00 · wave of 2 (topped up) · T-egf-correct-typos; T-egf-repro-sphere (continues)
- adoption (master): C-40 to C-43 (typos) under DEC-141 (579600d)
- T-egf-correct-typos (correct): C-40 to C-43 applied at eight sites (v2 f3a75ad); CHECK-1 minor (one marker at the end of a display row, harmless); each fix agrees with its Lean reading (EGF.coordJac, EGF.IsBackwardPolicy, EGF.GenerativeFlow)
- T-egf-repro-sphere (repro): still running
- corrections: 7 found, 2 proved, 6 adopted, 34 applied, 0 reviewed; 3 superseded
- v2: f3a75ad EGF-C40..C43 (nine batches since camera-ready)
- gates: corrections ✓, roadmaps ✓, v2 build ✓
- commits: 579600d c620586 3b42666 (+ this) (hub) · f3a75ad (v2)
- for the planner: l.759's 'for any $Y\subset\Statespace$' without 'measurable' (outside C-42's lines)
- next: top up with the next corrector (`wave`: -families or -captions)

## 2026-11-22 22:10 · wave of 2 (topped up) · T-egf-correct-families; T-egf-repro-sphere (continues)
- T-egf-correct-families (correct): C-28, C-31, C-32, C-33, C-49 applied (v2 a9c3b9d). CHECK-1 major: l.828 defined Q̄ as the algebraic real numbers, which made the newly quoted SU(d) theorem vacuous; B.3's lead-in still announced the spectral-gap route; l.821's free-group sentence was left unrestricted at d = 1 while l.293 now says d ≥ 2. The master extended C-32 (l.827-829: complex algebraic numbers, the lead-in on ergodicity) and C-28 (l.809, l.821, the l.818-820 conclusion; the S, T definition the corrector added to Theorem 3.5); one fix round; CHECK-2 minor
- T-egf-repro-sphere (repro): still running
- corrections: 7 found, 2 proved, 1 adopted, 39 applied, 0 reviewed; 3 superseded (left: the captions C-44, C-45, C-47; the spelling C-48; the experiments C-34, C-36, C-46)
- v2: a9c3b9d EGF-C28..C49 (ten batches since camera-ready)
- gates: corrections ✓, roadmaps ✓, v2 build ✓
- commits: 38fe786 29ed02e (+ this) (hub) · a9c3b9d (v2)
- for the planner (CHECK-1/2 of -families): proof text in Appendix B for the no-periodic-vector, T¹ and dense ⇒ ergodic routes (Lean: ergodic_torusAffine_of_noPeriodic, ergodicSMul_rotSphere); l.302's 'a continuous family of EGFs' (members at non-ergodic rotations are not EGFs); l.1022's 'theoretically minimal' (one move suffices); l.702's spectral-gap sentence; the leftover 'technical assumption' wording (l.293, l.307, l.836); l.888's sentence repeating the lead-in; and the audited marking of theo:universality_tori and theo:universality_sphere, whose corrected forms are now applied
- next: top up with T-egf-correct-captions

## 2026-11-22 21:30 · wave of 3 (topped up twice) · T-egf-correct-captions, T-egf-correct-spelling; T-egf-repro-sphere (continues)
- a pause at the start: lean-yamabe/scaffold/YamabeScaffold.lean and Rellich.lean were changed and unheld for about a minute (/atlas-team integrating T-yamabe-analysis); the tree check passed once it took the lease
- adoption (master): C-44, C-45, C-47 (2610b9b), C-48 (f535933) under DEC-141
- T-egf-correct-captions (correct): C-47, C-44, C-45 applied (v2 a261aa9); C-45's adopted 'in the second row' corrected in the register to 'in the second subfigure' after the corrector checked the panels; CHECK-1 minor
- T-egf-correct-spelling (correct): C-48 applied at nine sites (v2 49d6ed0); its l.828 site dropped (C-32 replaced the sentence); CHECK-1 clean
- T-egf-repro-sphere (repro): still running (earthquake arm; about an hour a run)
- corrections: 3 found, 2 proved, 1 adopted, 43 applied, 0 reviewed; 3 superseded (left: the experiments C-34, C-36, C-46)
- v2: 49d6ed0 EGF-C48 (twelve batches since camera-ready, eleven this session)
- gates: corrections ✓, roadmaps ✓, v2 build ✓
- commits: 2610b9b 7c943be 8c3342d f535933 e83a6fe a5445a1 (+ this) (hub) · a261aa9 49d6ed0 (v2)
- for the planner: '2 spirals' in subfigure b's subcaption, 'depths and width' in the star and 4-circles captions, 'their inverse' at v1 l.293, l.308 (l.440 is C-34's), v1 l.217 'be Riemannian manifold' (missing 'a')
- next: rule 2 (fewer than two ready: only T-egf-repro-ablations, behind the active sphere run): a planning run

## 2026-11-22 21:52 · planning run (rule 2: one target ready, behind the active sphere run)
- egf-planner (a824af0): the checkers' and correctors' minor findings of this session become C-50 to C-63; ready now: T-egf-kb-tori-sphere-def (master), T-egf-families-of-record (closer: the audited marking of theo:universality_tori and theo:universality_sphere), T-egf-correction-witnesses (closer), the corrector batches -notions (C-50 to C-52, C-56, C-57), -families-proofs (C-53 to C-55), -loss-hypotheses (C-58, C-59), -wording (C-60 to C-62), and T-egf-repro-ablations; -experiments gains C-63; T-egf-repro-sphere untouched (active)
- corrections: 63 entries (17 found, 2 proved, 1 adopted, 43 applied; 3 superseded)
- genuine readings: none. Choices noted for the master: C-56's 'one move on T^d, d ≥ 2, suffices' (a strengthening, drop it if DEC-144 does not cover it); stating the bound b ≥ 1 + N buys would add a result (an OQ on OQ-85's precedent, not part of C-58); the equation-counter gap is layout
- questions of fact for the author (the experiments batch): the l.440 move count and which SL₂(ℤ) elements; whether Table nll's EGF row is filtered, with what floor, k chosen on which split; whether the depth ablation l.1003 is on ℝ²; F_init on T² and S² and R's weight; the loss form, b, the backward factor and the training values of the reported T² runs; what l.713's '30 times smaller' compares (measured 2.0-2.5); l.496's six moves and the Moser Flow timing; the S, T of Theorem 3.5's minimal four moves
- gates: corrections ✓, roadmaps ✓, test_corrections + test_roadmap ✓
- next: the wave: T-egf-kb-tori-sphere-def, T-egf-families-of-record, T-egf-correction-witnesses, T-egf-correct-notions (adopt C-50 with C-52 first), with T-egf-repro-sphere continuing

## 2026-11-22 23:20 · wave of 5 (topped up) · T-egf-kb-tori-sphere-def, T-egf-families-of-record, T-egf-correction-witnesses, T-egf-correct-notions, T-egf-correct-families-proofs; T-egf-repro-sphere (continues)
- adoption (master): C-50, C-51, C-52, C-56, C-57 (de0e8e3), C-53, C-54, C-55 (f30e138) under DEC-141, DEC-144; C-58 proved (its witnesses graduated)
- T-egf-kb-tori-sphere-def (master): kb 0026-0033 (21c863b)
- T-egf-families-of-record (close): AUDIT-1 minor, both marks stand; graduated as EGF/FamiliesOfRecord.lean: theo:universality_tori and theo:universality_sphere marked in their corrected forms of record (C-28, C-31, C-49, C-54); C-56's move counts. New result, confirmed by the auditor: ¬(ii) gives ergodicity directly (EGF.isGroupErgodic_of_not_bgConditionII), so Bekka–Guivarc'h's Theorem 5 is not needed for Theorem 3.5 (recorded on C-28)
- T-egf-correction-witnesses (close): AUDIT-1 minor (wording, fixed at graduation); graduated as EGF/CorrectionWitnesses.lean: the zero-weight EGF refuting C-29's Theorem 3.4 in Definition 3.1's sense (C-50), the cat map (C-26), SwapM without a floor (C-58), universal non-mixing translations in every dimension (C-29, C-56)
- T-egf-correct-notions (correct): C-50, C-51, C-52, C-56, C-57 applied (v2 0e3320c); CHECK-1 minor, a short round by the master on its finding 1 (with C-50's definition 'an ergodic policy suffices' would be false: the convention sentence), CHECK-2 clean
- T-egf-correct-families-proofs (correct): C-53, C-54, C-55 applied (v2 01f6112); CHECK-1 minor
- T-egf-repro-sphere (repro): still running
- corrections: 8 found, 3 proved, 1 adopted, 51 applied, 0 reviewed; 3 superseded (left: C-58, C-59 loss hypotheses; C-60 to C-62 wording; C-34, C-36, C-46, C-63 experiments)
- ledger: 14/16 rows closed (bucket A); theo:spectral_gap_tori and theo:spectral_gap_sphere cited named Props (C)
- v2: 01f6112 EGF-C53,C54,C55 (fifteen batches since camera-ready); repro: 4d5b197 (sphere in progress)
- gates: lean-egf ✓ (1962 declarations, 19 modules), corrections ✓, roadmaps ✓, test_corrections + test_roadmap ✓, v2 build ✓; hub: red only on papers/yamabe (prop:nonpositive's Yamabe.Mfd.Reads.prop_nonpositive_csc not in its files: /atlas-team's lean-yamabe work in progress) and so gate-tests; egf green
- commits: de0e8e3 21c863b f79a58a f30e138 370d142 65396f7 b7245fa 55cd571 241f97e b565611 ca56ca3 (+ this) (hub) · 0e3320c 01f6112 (v2)
- for the planner: a strengthening entry if v2 should say Bekka–Guivarc'h's Theorem 5 is not needed for Theorem 3.5; l.919's dense-subgroup fact without its setting; l.901 'invariant' for 'almost invariant'; 'parameterized family of EGF(s)' at v1 l.238, l.277; C-51's 'satisfying (2)'; C-56's 'ask of the moves only'
- next: the next corrector (`wave`: -loss-hypotheses or -wording), the sphere reproduction continuing

## 2026-11-22 23:35 · wave of 2 (topped up twice) · T-egf-correct-loss-hypotheses, T-egf-correct-wording; T-egf-repro-sphere (continues)
- correction to the previous entry: its heading's time is 22:38, not 23:20
- adoption (master): C-58, C-59 (2b13668), C-60, C-61, C-62 (53e0408) under DEC-141 (C-58 also DEC-143)
- T-egf-correct-loss-hypotheses (correct): C-58, C-59 applied (v2 6a9c510); CHECK-1 minor
- T-egf-correct-wording (correct): C-60, C-61, C-62 applied (v2 225d9a9); CHECK-1 minor
- T-egf-repro-sphere (repro): still running (volcano seeds)
- corrections: 4 found (C-34, C-36, C-46, C-63: the experiments batch), 2 proved and 1 adopted (superseded), 56 applied, 0 reviewed
- ledger: 14/16 rows closed (bucket A), unchanged
- v2: 225d9a9 EGF-C60,C61,C62 (seventeen batches since camera-ready)
- gates: corrections ✓, roadmaps ✓, v2 build ✓
- commits: 2b13668 8dd4a7b 8da07f8 53e0408 1d84b61 579bbeb (+ this) (hub) · 6a9c510 225d9a9 (v2)
- for the planner (CHECK-1 of -loss-hypotheses and -wording): ν_train a probability on states at l.366; 'B trajectories in each of the two buffers' at l.392; t_max's font; v1 l.192's pair (F_out*, π*); v1 l.375 'as follow'; optional '4 circles', 'spin wheel', l.778 and l.872 'with λ̂ = λ'; and from earlier: Bekka–Guivarc'h's Theorem 5 not needed for Theorem 3.5 (a strengthening), l.919's dense-subgroup setting, l.901 'almost invariant', 'parameterized family of EGF(s)' at l.238, l.277, C-51's 'satisfying (2)', C-56's 'ask of the moves only'
- next: rule 2 (one target ready, behind the active sphere run): a short planning run

## 2026-11-23 00:10 · planning run (rule 2: one target ready, behind the active sphere run)
- egf-planner (37e681d): the last checkers' findings become C-64 to C-72 in two ready batches, T-egf-correct-precision (C-64 to C-70) and T-egf-correct-style (C-71, C-72); C-73, the self-contained proof that a group violating Bekka–Guivarc'h's (ii) acts ergodically (T-egf-families-of-record's result), in T-egf-correct-bg-direct
- master: C-73 proved (its anchors in the strict library) and, being a strengthening of a correct cited route that DEC-141 does not cover, raised as OQ-106 (c2cab0c); T-egf-correct-bg-direct blocked on it. OQ-106 (b) asks, optionally, whether Theorem 3.4 should read 'a parameterized family of generative flows' (Lean proves that form)
- T-egf-spectral-gap-so3 left planned: nothing waits on it, and SU(2) → SO(3) is not in Mathlib at the pin
- corrections: 73 entries (13 found, 3 proved, 1 adopted, 56 applied; 3 superseded)
- asks: OQ-106 (open); the eight questions of fact for the experiments batch (21:52 entry); the seventeen v2 batches await review
- next: T-egf-correct-precision, with T-egf-repro-sphere continuing

## 2026-11-23 00:15 · wave of 2 (topped up) · T-egf-correct-precision, T-egf-correct-style; T-egf-repro-sphere (continues)
- adoption (master): C-64 to C-70 (c2441d2), C-71, C-72 (1082324) under DEC-141
- T-egf-correct-precision (correct): C-64 to C-70 applied (v2 00f8f6f); CHECK-1 minor; C-65's inline definition of m put in words after the check (three underfull lines in Algorithm 1 removed, as the checker tested)
- T-egf-correct-style (correct): C-71, C-72 applied (v2 166f242); CHECK-1 minor; its sweep found no remaining slip of this session's kinds
- T-egf-repro-sphere (repro): still running
- corrections: 4 found (C-34, C-36, C-46, C-63: the experiments batch), 3 proved (C-22, C-23 superseded; C-73 on OQ-106), 1 adopted (C-24 superseded), 65 applied, 0 reviewed
- ledger: 14/16 rows closed (bucket A), unchanged
- v2: 166f242 EGF-C71,C72 (twenty batches since camera-ready)
- gates: corrections ✓, roadmaps ✓, v2 build ✓ (lean-egf and the ledger unchanged since the 22:38 gate)
- commits: c2441d2 6538bb2 dc4ad2a 1082324 c008bd2 5f4895f (+ this) (hub) · 00f8f6f 166f242 (v2)
- what remains: T-egf-repro-sphere (running), then T-egf-repro-ablations, then T-egf-repro-report; T-egf-correct-experiments (C-34, C-36, C-46, C-63) after the report and the author's answers to the eight questions of fact (21:52 entry); T-egf-correct-bg-direct (C-73) blocked on OQ-106; T-egf-spectral-gap-so3 (an optional stretch); T-egf-v2-package last
- for the planner (optional): missing articles in the captions of Figures 1b, 2, 3 and the depth ablation; 'the MLPs training', 'Learning rate is kept' in Appendix E; l.512 'An EGF family is built …' (with OQ-106 (b))
- next: wait for the sphere reproduction; no corrector batch is dispatchable

## 2026-11-23 · T-egf-repro-sphere done; T-egf-repro-ablations dispatched
- correction to the previous entry: its heading's time is 23:52 (2026-11-22), not 00:15
- T-egf-repro-sphere (repro): reproduced in LBrunswic/egf-reproduction 690bb6c (pushed, private; REPORT.md generated from the CSVs; about 7.7 GPU-hours, 3/1/2 seeds). Table nll's EGF row is not reproduced under any of the four scorings, nor with k chosen on the training split, nor with the test-split oracle (volcano −1.35 unfiltered, −1.50 filtered, against −2.31; earthquake 0.09, flood 0.66 floored, against −0.12, 0.56); the filter is worth 0.16-0.24 nats against the figure's 1.09; the model is about 2-2.5 times smaller than Moser Flow, not 30 (l.713). Explanations recorded (volcano's duplicated locations reward sharp peaks; unstated training values and protocol). Deviation: F_init density 1 (the pre-registered probability collapsed to uniform). Checked: the result files exist, make smoke passes, the guard was used, the GPU was used alone (0e17545, 1d1ea22)
- T-egf-repro-ablations (repro): dispatched (Appendix E, 59 arms, budget about 8 GPU-hours)
- next: wait for the ablations; then T-egf-repro-report, then T-egf-correct-experiments with the author's answers

## 2026-11-23 11:50 · idle: waiting on the author; the loop stops
- T-egf-repro-ablations: the experimenter ran its 109 runs to the end (the GPU idle from about 11:00; setup commits e2dadc5, 1d24e38 pushed) and was stopped by the author at about 11:40, before collecting and reporting; its partial artefacts stay uncommitted in ~/egf-reproduction (results/T-egf-repro-ablations/, README.md and scripts/profile_step.py modified). Not relaunched (the stop was the author's): the target is needs-ruling, asking whether to collect and report from the finished runs or drop it (ac7861d)
- rulings since the last entry: DEC-208, DEC-209, DEC-210 concern BTZ, Alexandrov and GFNBounds, not EGF
- what blocks the rest: T-egf-repro-report (needs the ablations or their drop); T-egf-correct-experiments (C-34, C-36, C-46, C-63: the report and the author's answers to the eight questions of fact of the 21:52 entry); T-egf-correct-bg-direct (C-73) on OQ-106; T-egf-v2-package last; T-egf-spectral-gap-so3 an optional stretch nothing waits on
- state: lean-egf 1962 declarations in 19 modules, sorry-free; the egf ledger 14/16 rows closed (the two cited spectral-gap theorems are named Props, C); corrections 73 entries: 65 applied, 3 superseded, C-73 proved (OQ-106), 4 found (the experiments batch); v2 at 166f242, twenty batches since camera-ready, for the author's review (git diff camera-ready..HEAD)
- asks: OQ-106; the ablations' fate; the eight questions of fact; the v2 review
- the loop stops (only the author's word blocks the remaining targets)

## 2026-12-09 20:16 · planning run, then wave of 2 · T-egf-spectral-gap-so3, T-egf-repro-report
- rulings since the last entry: none about EGF (DEC-211 to DEC-297 concern the architecture, BBS, Benzécri and others). DEC-213's standing delegation (generality, factorisation, conceptual distinctions) was given for BBS and keeps corrections of mathematics with the author: not used on OQ-106
- correction to the entry of 2026-11-23 11:50: the ablations' set-up commits e2dadc5, 1d24e38 had not been pushed (main was ahead of origin by 2); the report's push carried them today
- planning run (8bf77f58): the /restate loop's ten checked egf restatements against v2 at 166f242: all agree up to style except Theorem B.1's converse, which says less than its Lean (C-74, a strengthening); the optional wording findings became C-75, C-76, C-77 (batch T-egf-correct-experiments-wording, after the experiments batch); T-egf-repro-report split from the ablations (Appendix E's size ablations to T-egf-repro-report-ablations, planned) and made ready; T-egf-spectral-gap-so3 made ready (the pin unchanged, but lean-egf's toolkit makes it one closer's worth)
- master: C-74 proved (its anchors in the strict library); not adopted: DEC-144 rules « universal » as B.1's (i) over all densities (EGF.IsUniversalPolicy), which C-29's applied text already delivers, so the bounded-densities form is a strengthening of a true sentence (OQ-85's precedent): OQ-177 written, T-egf-correct-converse blocked on it
- T-egf-repro-report (repro): done, LBrunswic/egf-reproduction e1ded25, 884f541 (pushed; CPU only, generated from the committed CSVs, a rerun reproduces it). Not reproduced: Table nll's EGF row (volcano −1.55 ± 0.05 at best against −2.31), Fig. toyimg's EGF row and its ordering against DDPM, the RL magnitudes, the filter's size (0.16 nats against 1.09), l.713's ratio (2.0–2.5). Reproduced: the minimal checkerboard (periodic encoding only), Fig. RL_checkerboard qualitatively. Measured facts for C-34, C-36, C-63, C-77 in measured_facts.csv; C-36's finding quotes interim sphere numbers (−1.51, 0.15 nats; committed −1.50/−1.55, 0.16). Checked: files exist, guard.py, make smoke (62 tests), no GPU, the repository private
- T-egf-correct-experiments: needs-ruling, its question the eight facts of the 2026-11-22 21:52 entry (§11 of the report pairs each with what was measured)
- T-egf-spectral-gap-so3 (close): closed and graduated as EGF.SpectralGapSO3 (f943c865); AUDIT-1 minor, one wording round. At d = 3 (SO(3) on S²) l.830–833 holds under the SU(2) case of Bourgain–Gamburd's Theorem 1 alone, without stability under inverse (EGF.hasBGSpectralGap_sphere_three, EGF.spectralGapSphereReformulation_three; double cover EGF.su2ToSO3, algebraic and density lifts, Haar pushforward); non-vacuous at EGF.so3Witness and C-56's EGF.so3Pair. The gap is Bourgain–Gamburd's one-sided bound, not C-30's spectral radius (left open: ‖P‖ = 1 on L²₀ for any two rotations does not decide the radius). kb 0034–0039. No corrections entry rests on it; a strengthening of C-32 restoring v1's d = 3 sentence would need the author, with its notion of gap and C-33's index named
- corrections: 7 found, 4 proved, 1 adopted, 65 applied, 0 reviewed; 3 superseded (77 entries)
- ledger: 14/16 rows closed (bucket A); theo:spectral_gap_sphere stays DEC-187's named Prop (C), with its d = 3 consequence curated
- v2: 166f242 (unchanged); repro: 884f541 (the report)
- gates: lean-egf ✓ (2018 declarations, 20 modules, 0 sorry), corrections ✓, roadmaps ✓, unit tests ✓; hub: papers-check and gate-tests red on papers/bbs/certificate/restatements.toml (three bbs entries blocked on OQ-116, OQ-120, OQ-131, since ruled), held by the live /restate loop: its work in progress, not reverted
- commits: 8bf77f58 8929ab9e 80bbf072 d51bac34 c8ff2300 f943c865 9013f67b 84130930 e4ce9da9 (+ this) (hub) · e1ded25 884f541 (repro)
- asks: OQ-106 (Appendix B.2 by Fourier; Theorem 3.4's wording); OQ-177 (B.1's converse with bounded densities); the ablations' fate; the eight questions of fact (T-egf-correct-experiments); the v2 review (git diff camera-ready..HEAD, twenty batches)
- next: nothing dispatchable; every remaining target waits on the author. The loop stops

## 2026-12-10 13:40 · the long iteration of 2026-12-09/10 (DEC-298 to DEC-306), waves of up to 6
- rulings recorded from the author's words: DEC-298 (generator ablation, loss/buffer ablation, a spectral-gap estimator), DEC-299 (the estimator in Lean after a literature review), DEC-300 (loss landscape; headlines rerun reversed), DEC-301/302 (OQ-106, OQ-177 yes), DEC-303 (clean slate: v2's experiments minimal, questions of fact closed as not recorded), DEC-304 (Appendix E as an R² size study), DEC-305 (state-dependent α; quantitative convergence), DEC-306 (v2 = 166f242 is on arXiv; the package is a v3 candidate)
- literature (references/egf-spectral-gap): rounds 1-3 (24a0b51b: 39 papers, 1208 quotes), round 4 on α(x) (706b9ae0: 16 papers, 518 quotes); round 5 (quantitative convergence) running
- lean-egf, graduated (each AUDIT-1 minor unless noted): Operators, BurgerCones, SphereMoments (35673dc5), Bridges, RefuteSpherePlane (512c3341), RefuteTorus (30533bc4), TorusFourier (a123276a), Relations (06036d44), LossLandscape (eb7922a6), TorusDomination (8e3dfa24), Certificates (3a185421), CitedBourgainGamburdNorm (fa1f97fc), R6Dense (c2c9f592), BurgerTorus (3d1fd41e), SphereTests (f4c47223), EstimatorTorus (5677152d). Constants: minimal four moves 23/2640 ≤ gap ≤ 1/8 for every translation; Burger families (3−2√2)/8; ST2 = {S, T}: ‖P_b‖ = 1 yet summably L²-mixing for every translation with no cited Prop (EGF.twoMoves_summablyMixing); the ablation's 15 T² families certified by the executable estimator
- T-egf-sg-cited-bds (close): AUDIT-1 major: the named Prop BenoistDeSaxceSO3's non-symmetric case rests on the source's Remarks 1 and 3, which cannot give any two-point μ (EGF.spectralRadius_convOp₀_mul_inv_two); only the reviewer's [P] reduction backs it. Fix round sent: restrict the Prop to symmetric μ, prove the m-word reduction on L²₀(SO(3)), redo the six consumers through dense m-word differences (so3Pair m = 2, R3 m = 1)
- planning: the spectral-gap Lean plan (87df2bac, 17 targets), the α Lean plan (4dc79fc3, 8 targets: invariance, Kozlov, λ-preserving ready)
- corrections: C-73..C-80 adopted and applied (v2 ce54a97, edd6247, 41372c8, 63defab, 7ed22d7, 746f0f7); 0 found, 2 proved, 1 adopted, 77 applied, 3 superseded (80 entries); errata --format tex escapes TeX (33c51e18), --since lists changes after the uploaded commit (d4e73f6b)
- v2: c48e1dd, the v3 candidate with 'Changes from version 2' (12 corrections since 166f242); source_v2.tar.gz and preview_v2.pdf overwritten (DEC-306), checked with pdflatex alone
- repro: T-egf-repro-report (884f541), T-egf-impl-archaeology (ad71822, 65d1a9f), T-egf-ablation-generators (48 runs, 764e776), T-egf-loss-landscape-theory (409d109: the zero flow is not a local minimum in flow space on T²/S², b irrelevant there; the T² collapses happened while R dominated), T-egf-repro-ablations (105 runs, bc9c98d); T-egf-repro-reversed running on the GPU (63c8369, a45bb62, 51a6fe8)
- ledger: 14/16 rows closed (bucket A)
- gates: lean-egf ✓ (4604 declarations, 36 modules, 0 sorry), corrections ✓, roadmaps ✓, unit tests ✓; hub: gate-tests and papers-check red on papers/bbs/certificate/restatements.toml (three bbs entries blocked on OQ-116, OQ-120, OQ-131, since ruled), held by the live /restate loop: its work in progress, not reverted. One red of mine fixed: the egf ledger built before the graduation commit recorded the old lean-egf commit (rebuilt, 0d65d192)
- commits: 5677152d 27269f73 0d65d192 e38634ad and the list above (hub) · ce54a97..c48e1dd (v2) · e1ded25..51a6fe8 (repro)
- asks: OQ-178 (strengthenings: the minimal moves with an explicit rate for every translation; the Cesàro rate and the lazy policy); the v3 review (git diff camera-ready..HEAD, or the c48e1dd package); the pointer to the private LBrunswic/egf-reproduction in v2 before any upload
- next: running: T-egf-repro-reversed (GPU), T-egf-sg-cited-bds (fix round), T-egf-alpha-invariance, T-egf-alpha-kozlov, T-egf-quant-litreview (round 5); then T-egf-ablation-loss-buffer (experimenter), T-egf-alpha-preserving, the tori closers (gabber-galil, cited-cg, cited-kesten)

## 2026-12-22 · merge of interrupted work · T-egf-sg-cited-cg, T-egf-quant-torus, T-egf-quant-stopping
- The /egf-programme sessions of 2026-12-11 died before integrating; their files sat uncommitted and unleased. Merged at the author's request from an /ett-programme session.
- T-egf-sg-cited-cg (close): REPORT of 12-11, audited today, minor (one checklist row reworded). Conze-Guivarc'h's Corollary 3.12 proved, not cited; l.818 in C-30's reading for every constant positive weight vector under hBG, and for {S, T} with no cited Prop. Graduated 6de0448e.
- T-egf-quant-torus (close): file finished today (deprecations, a heartbeat timeout, a positivity goal), audited minor, three wording rows fixed. TV <= epsilon, the T^2 constants 2640/23 and 8/(3 - 2 sqrt 2) with no cited Prop, the Green operator. Graduated 6de0448e.
- T-egf-quant-stopping (close): the ten tagged sorrys proved today, audited minor (two local re-proofs replaced by Quant.Universality's lemmas). main.tex:187 is exactly E tau + D(S) = F_out(S)/F_init(S) + 1; equality under ergodicity; truncation within E tau/(t + 1). Graduated 4375add0.
- ledger: 14/16 rows closed (bucket A), unchanged; the three results recorded in notes, not as anchors.
- gates: lean-egf ✓ (5255 declarations, 43 modules, 0 sorry), egf roadmap ✓; ledgers 8a44b71c 8e519d91
- not touched: T-egf-repro-report-ablations stays active (experimenter; egf-reproduction's tree is clean, nothing to merge).

## 2026-12-22 23:30 · wave of 4 · T-egf-quant-estimate, T-egf-alpha-dirichlet, T-egf-alpha-near-constant, T-egf-repro-report-ablations
- rulings since the last entry: DEC-307 to DEC-313 concern ETT and the Lorentz package, not EGF
- T-egf-quant-estimate (close): graduated as EGF.Quant.Estimate. Algorithm 1's loss estimate is unbiased for the truncated occupation, Hoeffding sample sizes, the estimated loss controls the sampling error. AUDIT-1 major: the closer claimed the planned batch size (8) refuted, which is true only for a bound centred at the loss; fixed, the planned (8) proved; AUDIT-2 clean. The planned real-valued truncation bias (5) is false when E tau is infinite (refuted, corrected form proved)
- T-egf-alpha-dirichlet (close): graduated as EGF.Alpha.Dirichlet, AUDIT-1 minor, fixed. The Dirichlet and Mihail identities relative to any invariant measure, the gap comparison c m/M, mixing with a rate. It proves C-30's bounded-density remark for the operator relative to lambda (anchor added; the applied text unchanged)
- T-egf-alpha-near-constant (close): graduated as EGF.Alpha.NearConstant, AUDIT-1 minor, fixed. rho + delta < 1 gives the invariant density, uniqueness, decay and, for positive weights, universality; positivity is needed (a ZMod 3 counterexample)
- T-egf-repro-report-ablations (repro): done, LBrunswic/egf-reproduction 79c8208 (pushed, CPU only). 0 of 57 pictures reproduced, but our exact target drawn the same way also matches 0 of 57; of 22 caption readings 5 reproduced, 13 same direction and unresolved, 4 opposite and unresolved. Section 11 reworded to DEC-303
- for the planner: the two-spirals caption (v2 l.1584) says training becomes less stable « as shown by the 9x64 experiment », but its own 9x64 panel shows no visible break (picture TV 0.167 against a yardstick of 0.170), unlike the star's and four circles'; no corrections entry covers it (C-45 and C-76 are wording)
- corrections: 0 found, 2 proved, 1 adopted, 77 applied, 0 reviewed; 3 superseded (the three not applied are the superseded ones)
- ledger: 14/16 rows closed (bucket A), unchanged; the results are recorded in notes, not as anchors
- v2: c48e1dd, unchanged; repro: 79c8208
- gates: lean-egf ✓ (5681 declarations, 46 modules, 0 sorry), corrections ✓, roadmaps ✓, unit tests ✓, v2 not touched; hub: make check green
- commits: 0acbf56d ff85b369 6f29e158 fded464c 892a3109 00d932bb 840e6580 (hub) · none (v2) · 26db9c5 5f66930 341bbc3 79c8208 (repro)
- asks: OQ-178 (the two strengthenings in v2); the v3 review (git diff camera-ready..HEAD, or the c48e1dd package)
- not dispatched: T-egf-ablation-loss-buffer, the GPU being held by a vLLM process (23 of 24 GB)
- next: T-egf-ablation-loss-buffer, T-egf-sg-gabber-galil, T-egf-sg-estimator-sphere, T-egf-quant-linfty

## 2026-12-23 00:25 · wave of 3 · T-egf-quant-linfty, T-egf-sg-gabber-galil, T-egf-sg-estimator-sphere
- rulings since the last entry: DEC-314 and DEC-315 concern BBS, not EGF
- T-egf-quant-linfty (close): graduated as EGF.Quant.LInfty, AUDIT-1 minor, fixed. Total variation 1 from lambda at every step for any finite lambda-preserving family (the planned symmetry is not needed), no L-infinity rate, no bounded inverse; on T^2 beside the L2 gap 23/2640. C-18 confirmed
- T-egf-sg-gabber-galil (close): graduated as EGF.SpectralGap.GabberGalilTorus, AUDIT-1 minor, fixed. Norm at most sqrt(3)/2 for the shears by m, m' with |m m'| >= 4 at every translation, sharp at zero translations; Sanov4's certified gap goes from 51/2378 to 1 - sqrt(3)/2. It does not reach the minimal four moves: the unit shears exceed sqrt(3)/2
- T-egf-sg-estimator-sphere (close): graduated as EGF.SpectralGap.EstimatorSphere, AUDIT-1 minor (docstrings), fixed. Upper bounds on the gap for the ablation's S^2 families, no gap for AxisZ and Oct6, density certified from traces, existence only under BourgainGamburdTheorem1; no unconditional lower bound. The Haar rows concern exact rotations within 2e-6 of the config's decimals
- corrections: 0 found, 2 proved, 1 adopted, 77 applied, 0 reviewed; 3 superseded (unchanged)
- ledger: 14/16 rows closed (bucket A), unchanged; the results are recorded in notes
- v2: c48e1dd, unchanged; repro: 79c8208, unchanged
- gates: lean-egf ✓ (6354 declarations, 49 modules, 0 sorry), corrections ✓, roadmaps ✓, unit tests ✓, v2 not touched; hub: make check green
- commits: 597a5c26 342ba36e d5718b97 e87b5328 (hub)
- asks: OQ-178; the v3 review; the two-spirals caption (previous entry)
- not dispatched: T-egf-ablation-loss-buffer, the GPU still held by a vLLM process
- next: T-egf-alpha-conductance, T-egf-quant-exact, T-egf-quant-families, and T-egf-ablation-generators-gaps (CPU) in the experimenter's slot

## 2026-12-23 00:50 · wave of 4 · T-egf-alpha-conductance, T-egf-quant-exact, T-egf-quant-families, T-egf-ablation-generators-gaps
- rulings since the last entry: DEC-316 concerns BBS, not EGF
- T-egf-alpha-conductance (close): graduated as EGF.Alpha.Conductance, AUDIT-1 minor, fixed. Edge-symmetric conductances in [a, A]: an explicit reversible invariant measure, the gap 1 - (a/A)(1 - r), universality; for a softmax head with edge-symmetric logits bounded by B, a/A = exp(-2B). A generic softmax head is not in the class
- T-egf-quant-exact (close): graduated as EGF.Quant.Exact, AUDIT-1 minor, fixed. Exact finite outflows through the Green solution, the least E tau, attained; for the minimal four moves on T^2 at every fixed translation, some bounded density arbitrarily close to 1 has no exact finite outflow to the uniform target (closed graph, not explicit). Added to C-18's refutations; the family with free translations is not refuted
- T-egf-quant-families (close): graduated as EGF.Quant.Families, AUDIT-1 minor, fixed. Rates for the ablation's eight gapped T^2 families; at F_init = lambda, M = 10, epsilon = 1/100: E tau at most 401 (Sanov4), 6521 (minimal moves), 170101 (ST2), each + 1/200. S^2 conditionally. Kesten's constants left out
- T-egf-ablation-generators-gaps (repro): done, LBrunswic/egf-reproduction 1b68e58 (pushed, CPU only). 132 certificates attached to the 25 families; no gap-against-metric correlation is supported: the families with and without a gap overlap on every metric, and the bounds are for constant weights
- for the planner: (1) v2 l.805 (C-56's applied text) and l.906: « the outflow is a convergent series » / « gives the outflow as a convergent series » is false for an exact outflow (EGF.minimalMoves_series_not_liftable) and loosely worded for the epsilon-exact one the context means; AUDIT-1 of T-egf-quant-exact proposes « is obtained from the partial sums of a convergent series » / « gives the outflow from the partial sums of a convergent series », as l.770 already says. (2) the two-spirals caption (entry of 2026-12-22 23:30)
- open mathematics, not planned: does one f_init defeat every translation, or trainable weights, at once?
- corrections: 0 found, 2 proved, 1 adopted, 77 applied, 0 reviewed; 3 superseded
- ledger: 14/16 rows closed (bucket A), unchanged
- v2: c48e1dd, unchanged; repro: 1b68e58
- gates: lean-egf ✓ (6619 declarations, 52 modules, 0 sorry), corrections ✓, roadmaps ✓, unit tests ✓, v2 not touched; hub: make check green
- commits: a1b1b1bb 429b6a79 32e48933 9a46f79b a9d8caaf 7636d23d (hub) · 24abf7f 1b68e58 (repro)
- asks: OQ-178; the v3 review
- not dispatched: T-egf-ablation-loss-buffer, the GPU still held by a vLLM process
- next: T-egf-alpha-torus, T-egf-alpha-limits, T-egf-sg-cited-kesten

## 2026-12-23 01:45 · wave of 3 · T-egf-alpha-torus, T-egf-alpha-limits, T-egf-sg-cited-kesten; re-audit of eight graduated files
- rulings since the last entry: DEC-317, DEC-318 concern BBS, not EGF
- T-egf-alpha-torus (close): graduated as EGF.Alpha.Torus. AUDIT-1 major: the headline gave its conclusions for a parameter the theorem picks, not for every parameter whose head lies in a class; fixed; AUDIT-2 clean. Three classes at the minimal four moves: lambda-preserving (23a/660), edge-symmetric logits (exp(-2B) 23/2640), within 23/2640 of uniform; each with a non-constant instance; nothing places a trained head in a class
- T-egf-alpha-limits (close): graduated as EGF.Alpha.Limits, AUDIT-1 minor, fixed, AUDIT-2 clean. An ergodic EGF on the circle with weights in {1/3, 2/3} and no finite equivalent invariant measure; the two planned cited Props are proved, so no hypothesis is left. Theorem B.1's hypothesis can fail; its conclusion for this policy is undecided; nothing printed is refuted
- T-egf-sg-cited-kesten (close): graduated as EGF.SpectralGap.CitedKesten. AUDIT-1 major: pardo2018cone's Theorem B.3 (0.926762) is false as printed; checked independently by the master in exact arithmetic (at least 0.9617) and refuted in Lean (EGF.not_pardoTheoremB3Printed); the bound for {(ST)^±1, T^±1} withdrawn in SYNTHESIS, the note (erratum), the roadmap. AUDIT-2: the Lean file clean, wording points fixed as the auditor wrote them. Under BekkaTorusRegular and PardoPSL2Bound (T3): norm below 0.9824815 for the minimal moves; Pardo's Theorem 4.3 is not contradicted by the finite sections, and not proved
- **process**: CAMPAIGN.md graduates only a file whose last audit is clean. Eight files of the last three waves had been graduated after a minor audit plus fixes, not re-audited. Re-audited today (AUDIT-2, AUDIT-3): no wrong statement; one false docstring sentence (EstimatorSphere: sqrt(5)/3 called a gap; the gap is 1 - sqrt(5)/3) and four curation notes missing hypotheses, all the master's text, corrected; five old names in the Kozlov note repaired. From now on every fix is re-audited before graduation, the master's notes included. Earlier waves' files graduated on minor audits (T-egf-quant-torus, -stopping, -sg-cited-cg and before) were not revisited
- for the planner, with the two points of the previous entries: whether the older minor-audited files deserve a re-audit; Theorem B.6 of pardo2018cone, suspect for the same reason, unexamined
- corrections: 0 found, 2 proved, 1 adopted, 77 applied, 0 reviewed; 3 superseded
- ledger: 14/16 rows closed (bucket A), unchanged
- v2: c48e1dd, unchanged; repro: 1b68e58
- gates: lean-egf ✓ (7068 declarations, 55 modules, 0 sorry), corrections ✓, roadmaps ✓, unit tests ✓, papers/egf ✓; hub: RED on the ledgers of ett, barbot, ers-predictability, sbierski-mghd, sbierski-schwarzschild (and gate-tests, which re-runs papers-check): stale against lean-causal/Causal/CBG and Causal/Flat, being edited under the live /ett-programme lease; its work in progress, not reverted
- commits: 9ae550fb d568c0ed 188c5a80 4c2d9f28 be3f0d08 (hub)
- asks: OQ-178; the v3 review; whether to tell pardo2018cone's author about Theorem B.3
- not dispatched: T-egf-ablation-loss-buffer, the GPU still held by a vLLM process
- next: T-egf-quant-alpha, T-egf-quant-mse; then a planning run

## 2026-12-23 02:15 · wave of 2 · T-egf-quant-alpha, T-egf-quant-mse
- rulings since the last entry: none about EGF
- T-egf-quant-alpha (close): graduated as EGF.Quant.Alpha, AUDIT-1 minor, fixed, AUDIT-2 clean. Sampling-time bounds for the three classes of state-dependent weights at the minimal four moves: at F_init = lambda, M = 10, epsilon = 1/100, E tau at most 13071 (lambda-preserving, a = 1/8), 27721 (edge-symmetric logits, exp(2B) = 2), 12624 (logits within 1/480), each + 1/200, against 6521 for uniform weights
- T-egf-quant-mse (close): graduated as EGF.Quant.PathAverage, AUDIT-1 minor, fixed, AUDIT-2 clean. The exact stationary variance, the burn-in mean square error, the pseudo-spectral gap; Hoeffding tails under the named Prop FanJiangSunHoeffding, checked against the PDF and on about 1500 chains. The roadmap's planned bias exponent n0 + 1 was wrong (n0): refuted and corrected. A remark: rudolf2012explicit (arXiv v2) has an off-by-one in Lemma 2.10 (2.3), Lemma 3.25 (3.13) and what follows; Theorem 3.41 at p = infinity, non-reversible, is proved as we use it
- process: the master's draft note on T-egf-quant-mse was false as worded (no mean zero, no norm gap) and its note on T-egf-quant-alpha imprecise; both caught by the audits before any commit and replaced. A first « hub gate » of this wave had run in lean-egf by mistake and was discarded; the gate below is the real one
- corrections: 0 found, 2 proved, 1 adopted, 77 applied, 0 reviewed; 3 superseded
- ledger: 14/16 rows closed (bucket A), unchanged
- v2: c48e1dd, unchanged; repro: 1b68e58
- gates: lean-egf ✓ (7252 declarations, 57 modules, 0 sorry), corrections ✓, roadmaps ✓, unit tests ✓, papers/egf ✓; hub: RED on the ledgers of ett, barbot, ers-predictability, sbierski-mghd, sbierski-schwarzschild (and gate-tests, which re-runs papers-check): lean-causal is being edited under the live /ett-programme lease; not reverted
- commits: 8eafc624 ba82e538 8028d355 c20c7312 (hub)
- asks: OQ-178; the v3 review; whether to tell pardo2018cone's author about Theorem B.3
- not dispatched: T-egf-ablation-loss-buffer, the GPU still held by a vLLM process
- next: a planning run: no ready Lean target is left

## 2026-12-23 03:25 · planning run, then wave of 5 · T-egf-alpha-universal-criterion, T-egf-sg-four-moves-sharp, T-egf-quant-lower-bound, T-egf-correct-series-caption; T-egf-alpha-head-pilot running
- rulings since the last entry: DEC-319 concerns BBS, not EGF
- planning run: 18 targets added (Lean, a re-audit in four passes of the 39 packages graduated on a minor audit, a corrector batch, the v3 package, four experiments), C-81 and C-82 found
- T-egf-alpha-universal-criterion (close): graduated as EGF.Alpha.Liouville, AUDIT-3 clean. For lambda finite and any Markov kernel, universal iff every bounded superharmonic function is a.e. constant; no invariant measure is needed. The half-circle policy of T-egf-alpha-limits is universal for every irrational angle, so Theorem B.1's hypothesis is sufficient and not necessary; finite cannot be weakened to sigma-finite. Checked against a linear program on 1500 random chains
- T-egf-sg-four-moves-sharp (close): graduated as EGF.SpectralGap.FourMovesSharp, AUDIT-2 clean. The minimal four moves: norm at most 92593/94400 at every translation with no cited Prop (gap at least 1807/94400, against 23/2640), above 0.98053 at zero translations; the unit shears exactly (1 + 2 sqrt 2)/4 there. It beats the conditional bound through pardo2018cone
- T-egf-quant-lower-bound (close): graduated as EGF.Quant.LowerBound, AUDIT-3 clean. E tau at least q^2/(2 K lambda(B)) + q/2 for lambda-preserving policies; the factor M of the upper bounds is needed; only log M for arbitrary weights. At the worked numbers 5.4 against 6521: far apart, and the auditor's hand argument (not in Lean) gives at least 652 for the constructed flow itself
- T-egf-correct-series-caption (correct): C-81 adopted (DEC-141) and applied at two places, CHECK-1 minor (the register's summary lacked lambda invariant, fixed), v2 dd23fb9. C-82 not adopted: no ruling covers it, OQ-182
- T-egf-alpha-head-pilot (repro, CPU): active, its agent at work
- corrections: 1 found, 2 proved, 1 adopted, 78 applied, 0 reviewed; 3 superseded
- ledger: 14/16 rows closed (bucket A), unchanged
- v2: dd23fb9 (C-81), after the package of c48e1dd; repro: 1b68e58
- gates: lean-egf ✓ (7707 declarations, 60 modules, 0 sorry), corrections ✓, roadmaps ✓, unit tests ✓, v2 build ✓, papers/egf ✓; hub: RED on papers/ett's ledger (and gate-tests, which re-runs papers-check): lean-causal is being worked on under the live /ett-programme lease; not reverted
- commits: fdf6b228 c60a43cc 1256c256 b418bec8 954223e1 a578c814 (hub, and the planning commit) · dd23fb9 (v2)
- asks: OQ-178 (its figure is now 1807/94400; the auditor confirmed a sentence for v2), OQ-182, the v3 review, whether to tell pardo2018cone's author about Theorem B.3
- not dispatched: T-egf-ablation-loss-buffer (GPU held by a vLLM process); T-egf-v3-package (waits on OQ-178 and OQ-182, to be built once)
- next: T-egf-alpha-not-universal, T-egf-sg-torus-dim, T-egf-reaudit-marked

## 2026-12-23 04:20 · wave of 3 · T-egf-alpha-not-universal, T-egf-sg-torus-dim, T-egf-reaudit-marked; T-egf-alpha-head-pilot running
- rulings since the last entry: none about EGF
- T-egf-alpha-not-universal (close): graduated as EGF.Alpha.NotUniversal, AUDIT-3 clean. Five lambda-preserving homeomorphisms of a compact totally disconnected space, group ergodic, continuous weights bounded below: ergodic for lambda and not universal. With the half-circle policy (universal without a finite invariant measure) it shows Theorem B.1's finite invariant measure is neither necessary nor removable. Open on a connected manifold with three or more moves
- T-egf-sg-torus-dim (close): graduated as EGF.SpectralGap.TorusDim, AUDIT-3 clean. Gaps on T^d at every translation, uniform weights, no cited Prop: (1 - c)/ceil(d/2) for planar families on covering pairs (2d moves, d even), (3 - 2 sqrt 2)/(2d) for the 2d(d - 1) elementary moves, better than the conditional bound for every d >= 3; order 1/d at zero translations
- T-egf-reaudit-marked (master): backward-policy, headline, sampling, sampling-corollaries, universality, families-of-record, def-egf, loss: no wrong theorem, every mark faithful, about a hundred docstring, note and register edits, every last audit clean. T-egf-reaudit-anchors is next (31 packages left in three passes)
- T-egf-alpha-head-pilot (repro, CPU): implemented, pre-registered and pushed (LBrunswic/egf-reproduction a1c112b), the queue started 04:12 UTC under an 8 h cap; watch runs/T-egf-alpha-head-pilot/logs/queue.log, collect with scripts/collect_alpha_head_pilot.py then scripts/report_alpha_head_pilot.py. Tracked files of that repository stay untouched while it runs
- for the planner: an optional wording of v2 l.292 (« if the family contains an ergodic policy, then the family is universal » holds through l.240's convention only), text in AUDIT-1 of T-egf-alpha-not-universal; not an error, so not covered by DEC-141
- corrections: 1 found, 2 proved, 1 adopted, 78 applied, 0 reviewed; 3 superseded
- ledger: 14/16 rows closed (bucket A), unchanged
- v2: dd23fb9; repro: a1c112b
- gates: lean-egf ✓ (8012 declarations, 62 modules, 0 sorry), corrections ✓, roadmaps ✓, unit tests ✓, v2 not touched; hub: make check green
- commits: ee367fd1 37fc5839 a8dae808 2209887e (hub) · a1c112b (repro)
- asks: OQ-178, OQ-182, the v3 review, whether to tell pardo2018cone's author about Theorem B.3
- not dispatched: T-egf-ablation-loss-buffer (GPU held by a vLLM process; and the pilot holds the experimenter's slot); T-egf-v3-package (waits on OQ-178 and OQ-182)
- next: T-egf-quant-exact-generic, T-egf-alpha-density-tails, T-egf-reaudit-anchors; then T-egf-quant-sharp-constants

## 2026-12-23 05:35 · wave of 3 · T-egf-quant-exact-generic, T-egf-alpha-density-tails, T-egf-reaudit-anchors; T-egf-alpha-head-pilot running
- rulings since the last entry: none about EGF
- T-egf-quant-exact-generic (close): graduated as EGF.Quant.ExactGeneric, AUDIT-2 clean. Minimal four moves, uniform target: for every countable set of translations one bounded source arbitrarily close to 1 has no exact finite outflow at any of them, and none on a dense G_delta of translations, which may be null; rational weights and translations included. Added to C-18's refutations. Every translation at once, or almost every one: open
- T-egf-alpha-density-tails (close): graduated as EGF.Alpha.DensityTails, AUDIT-2 clean. Moments of the invariant density: h and 1/h in L^15 within 1/1600 of uniform; 1/h in L^(1/18) for weights at least 1/8, qualitative only; the planned high tail is no gain over Markov, proved
- T-egf-reaudit-anchors (master): inflow-nonsingular, mixing-criteria, universality-ergodic, correction-witnesses, families, families-sphere, tori-minimal, sphere-dense-ergodic: no wrong theorem, every correction applied in v2 supported by its anchor, about ninety edits, every last audit clean. 23 packages left in two passes. Line references drift with every docstring edit: a script (declaration, file:line) found six stale ones beyond the audits
- T-egf-alpha-head-pilot (repro, CPU): gate passed (free head, exact TV 0.166, 0.170, 0.184 against 0.30); the paired blocks are running
- for the planner: T-egf-quant-alpha's class 3 without h >= m > 0, through 1/h in L^15 and truncating F_term: plausible to the auditor, with a power of 1/epsilon instead of a constant
- corrections: 1 found, 2 proved, 1 adopted, 78 applied, 0 reviewed; 3 superseded
- ledger: 14/16 rows closed (bucket A), unchanged
- v2: dd23fb9; repro: a1c112b
- gates: lean-egf ✓ (8170 declarations, 64 modules, 0 sorry), corrections ✓, roadmaps ✓, unit tests ✓, v2 not touched; hub: make check green
- commits: 0f625ef4 e42ddee8 ca051f9a 4343fd42 (hub)
- asks: OQ-178, OQ-182, the v3 review, whether to tell pardo2018cone's author about Theorem B.3
- not dispatched: T-egf-ablation-loss-buffer (GPU held by a vLLM process); T-egf-v3-package (waits on OQ-178 and OQ-182)
- next: T-egf-quant-sharp-constants, T-egf-reaudit-constants; then a planning run

## 2026-12-23 06:26 · wave of 2 · T-egf-quant-sharp-constants, T-egf-reaudit-constants; T-egf-alpha-head-pilot running
- rulings since the last entry: none about EGF
- T-egf-quant-sharp-constants (close): graduated as EGF.Quant.SharpConstants, AUDIT-3 clean. At F_init = lambda, F_term <= 10 lambda, epsilon = 1/100, each + 1/200: minimal four moves E tau <= 2961 (296 terms; 6521 before), unit shears 1311 (2641), the three classes 5941, 12601, 3807 (13071, 27721, 12624); the near-uniform class to sum delta < 1807/94400; path-average factor 186993/1807 (5257/23)
- T-egf-reaudit-constants (master): sg-operators, sg-bridges, sg-torus-domination, sg-burger-torus, sg-relations, quant-torus, quant-stopping, alpha-preserving: no wrong theorem, no wrong constant, about ninety edits, every last audit clean. 15 packages left (T-egf-reaudit-rest)
- registers: OQ-178 corrected and updated (1283bdcd): (b) had claimed the lazy policy's mixing for any lambda-preserving kernel, Lean proves it for constant weights and invertible lambda-preserving moves; (a) now gives 1807/94400 and the sentence confirmed by the audit
- T-egf-alpha-head-pilot (repro, CPU): checkerboard seed 0, exact TV: free 0.166, edge-symmetric 0.149 (B = 0.5) and 0.183 (B = 2); one seed, no reading
- corrections: 1 found, 2 proved, 1 adopted, 78 applied, 0 reviewed; 3 superseded
- ledger: 14/16 rows closed (bucket A), unchanged
- v2: dd23fb9; repro: a1c112b
- gates: lean-egf ✓ (8244 declarations, 65 modules, 0 sorry), corrections ✓, roadmaps ✓, unit tests ✓, v2 not touched; hub: RED on papers/ett's ledger only (and gate-tests, which re-runs papers-check): stale against lean-causal and the ett curation, under work by the live /ett-programme loop; not reverted
- commits: 07d53ef7 1283bdcd f07452ea 0257b0d9 359870c7 (hub)
- asks: OQ-178, OQ-182, the v3 review, whether to tell pardo2018cone's author about Theorem B.3
- not dispatched: T-egf-ablation-loss-buffer (GPU held by a vLLM process); T-egf-v3-package (waits on OQ-178 and OQ-182)
- next: a planning run (no Lean target is ready), then T-egf-reaudit-rest

## 2026-12-23 07:32 · wave of 4 · T-egf-quant-exact-steering, T-egf-quant-uniform-cost, T-egf-alpha-torus-sink, T-egf-quant-flow-litreview; T-egf-alpha-head-pilot running
- rulings since the last entry: none about EGF
- before the wave: the second planning run of 2026-12-23 wrote these targets and the two below
- T-egf-quant-exact-steering (close): graduated as EGF.Quant.ExactSteering, AUDIT-4 clean. State-dependent weights make flow matching exact: J_i = w_i (u - u o Phi_i)^+, (I - P)u = f_init - f_term, |F_out| <= |phi|_2 / sqrt(2(1 - c)); minimal four moves at paired translations, M = 10: E tau <= 16.34. With all measurable softmax heads the family is universal as printed. For finitely many continuous parameters it is not, by hand only (AUDIT-3, finite_parameter_statement); not in Lean
- T-egf-quant-uniform-cost (close): graduated as EGF.Quant.UniformCost, AUDIT-2 clean. Centred square, M = 10: uniform weights need E tau >= 33.129 and 2229.51 suffices; the worst case over targets <= M lam is of order M, for a fixed policy and epsilon
- T-egf-alpha-torus-sink (close): graduated as EGF.Alpha.TorusSink, AUDIT-2 clean. Weights >= a, a < 1/11, on the minimal four moves with a common fixed point: not universal. Open: floors from 1/11 to about 0.2484, continuous weights, no common fixed point, S^2
- T-egf-quant-flow-litreview (planner): done, 990e6450, 18 papers. The policy is prior art on finite graphs (electric walk: kelner2010electric, kolesov2026electric); its length bound through the gap was not found stated
- held docstring edits applied at graduation were audited too (AUDIT-5 minor, AUDIT-6 clean): the master's 'unavoidable for conductance policies' overclaimed; the theorem has conductances in [a, A] and the factor a/A
- process slip: the graduation script wrote lean-egf/EGF, EGF.lean and kb before their leases were taken; no other loop held them, leases taken right after
- T-egf-alpha-head-pilot (repro, CPU): checkerboard seed 0, exact TV: free 0.166, edge-symmetric 0.149 (B = 0.5), 0.183 (B = 2), 0.145 (B = 8), uniform 0.480; seed 1 running; one seed, no reading
- corrections: 1 found, 2 proved, 1 adopted, 78 applied, 0 reviewed; 3 superseded
- ledger: 14/16 rows closed (bucket A), unchanged
- v2: dd23fb9; repro: a1c112b
- gates: lean-egf ✓ (8639 declarations, 68 modules, 0 sorry), corrections ✓, roadmaps ✓, unit tests ✓, v2 not touched; hub: make check green
- commits: fa6a0c62 a534c13f 990e6450 9ea19b0c 663dd74a 52425371 103e3ff2 (hub)
- asks: OQ-178, OQ-182, the v3 review (and v2 l.292), whether to tell pardo2018cone's author about Theorem B.3
- not dispatched: T-egf-ablation-loss-buffer (GPU held by a vLLM process); T-egf-v3-package (waits on OQ-178 and OQ-182)
- for the planner: a closer target for the finite-parameter theorem
- next: T-egf-quant-source-head, T-egf-quant-uniform-log; then T-egf-reaudit-rest

## 2026-12-23 08:14 · wave of 2 · T-egf-quant-source-head, T-egf-quant-uniform-log; T-egf-alpha-head-pilot running
- rulings since the last entry: none about EGF
- T-egf-quant-source-head (close): graduated as EGF.Quant.SourceHead, AUDIT-3 clean. One scalar V, weights w_i V(Phi_i x)/PV(x), constant backward weights; from F_init = lambda within epsilon with E tau <= 1 + epsilon/2 + a + T, T = ceil(log(sqrt(M - 1)/epsilon)/g), at every translation of the minimal four moves: 297.01 at M = 10, 418.01 at M = 1000 (epsilon = 1/100). A separation from uniform forward weights is proved at M = 1000 only
- T-egf-quant-uniform-log (close): graduated as EGF.Quant.UniformLog, AUDIT-3 clean. Uniform weights, zero translations, centred square: least E tau of order M log(1/epsilon) on both sides, M >= 10 and epsilon <= M^-100 or M >= 20 and epsilon <= M^-12; no flow with finite E tau is exact (M >= 9.06). At M = 10 it beats 33.129 only at extreme precision (numerically about 10^-57, 10^-30 for the best form of the bound). SYNTHESIS V5 updated
- T-egf-alpha-head-pilot (repro, CPU), exact TV, seeds 0 and 1: free 0.166, 0.170; edge-symmetric B = 0.5: 0.149, 0.403; B = 2: 0.183, 0.195; B = 8: 0.145, running. The B = 0.5 seed is unexplained; no reading before the third seed and the report
- corrections: 1 found, 2 proved, 1 adopted, 78 applied, 0 reviewed; 3 superseded
- ledger: 14/16 rows closed (bucket A), unchanged
- v2: dd23fb9; repro: a1c112b
- gates: lean-egf ✓ (8860 declarations, 70 modules, 0 sorry), corrections ✓, roadmaps ✓, unit tests ✓, v2 not touched; hub: 4 new reds at 93d16f2b (papers-check of ers-predictability, sbierski-mghd, sbierski-schwarzschild; gate-tests, which re-runs it): the run started while /ett-programme had committed Lean but not yet its ledgers (4cf28a3d); papers-check and gate-tests re-run alone after it, green; the full make check was not repeated
- commits: c023ab12 9cfda87c 93d16f2b (hub)
- asks: OQ-178, OQ-182, the v3 review (and v2 l.292), whether to tell pardo2018cone's author about Theorem B.3
- not dispatched: T-egf-ablation-loss-buffer (GPU held by a vLLM process); T-egf-v3-package (waits on OQ-178 and OQ-182)
- for the planner: the source head from a general F_init (source-head AUDIT-1, statement and constants); the finite-parameter theorem (exact-steering AUDIT-3)
- next: a planning run (no closer target is ready), then T-egf-reaudit-rest

## 2026-12-23 08:52 · planning run, then wave of 3 · T-egf-quant-two-heads, T-egf-quant-finite-parameters, T-egf-quant-source-head-general; T-egf-alpha-head-pilot running
- rulings since the last entry: none about EGF
- planning run (third of 2026-12-23): the three targets below; T-egf-alpha-source-head-pilot updated to the graduated numbers, with its prediction and what refutes it. The two ledger rows not closed (theo:spectral_gap_tori, theo:spectral_gap_sphere) are cited theorems kept as named Props by DEC-141: 14/16 is the end state unless the author exempts them
- T-egf-quant-two-heads (close): graduated as EGF.Quant.TwoHeads, AUDIT-2 clean. Weights w_i (U(x) + V(Phi_i x)), U, V >= 0: exact flow matching between any two bounded densities once a power of P strictly contracts the mean-zero L2 functions, no inverse moves. Minimal four moves, every translation: E tau <= 147.5 from lambda at M = 10, 269.3 at M = 1000; {S, T} alone: 8441 at M = 10. Definition 3.2 as printed holds for measurable heads. No literature check, no novelty claimed
- T-egf-quant-finite-parameters (close): graduated as EGF.Quant.FiniteParameters, AUDIT-2 clean. On T^d, sigma-compact parameters with translations and edge flows continuous in them (L1 norm): never exactly universal, a continuous source within any delta of 1 is missed; trigonometric heads on T^2 are epsilon-universal and not exact. For the paper's networks it is conditional: the output activation is not stated, and the runs parameterized the reversed flow (C-78), which is by hand only. Three declarations added to C-18's refutations, corrected text unchanged
- T-egf-quant-source-head-general (close): graduated as EGF.Quant.SourceHeadGeneral, AUDIT-2 clean. One scalar function from any bounded source, outflow mass a + T M_0; the factor M_0 is needed for the outflow mass, not proved for E tau; not exactly universal for the minimal four moves, at any translation
- T-egf-alpha-head-pilot (repro, CPU), exact TV, seeds 0, 1, 2: free 0.166, 0.170, 0.184; edge-symmetric B = 0.5: 0.149, 0.403, 0.163; B = 2: 0.183, 0.195, 0.132; B = 8: 0.145, 0.221, running; uniform 0.480, 0.472
- an auditor removed its scratch files with the pattern /tmp/aud_*: plain files of other sessions with that prefix may be lost; it reported it, repository untouched
- corrections: 1 found, 2 proved, 1 adopted, 78 applied, 0 reviewed; 3 superseded
- ledger: 14/16 rows closed (bucket A), unchanged
- v2: dd23fb9; repro: a1c112b
- gates: lean-egf ✓ (9133 declarations, 73 modules, 0 sorry), corrections ✓, roadmaps ✓, unit tests ✓, v2 not touched; hub: RED on papers/ers-predictability only (and gate-tests, which re-runs papers-check), re-run at 27a351a6: two declarations of lean-lorentz/Lorentz/QuasilinearNesting.lean not found in the files their rows list; work of the live /ett-programme loop, not reverted. Pushed up to 8428db3e, without its commits
- commits: 13ac1a07 fde3619b 9ab2bbdc 8428db3e (hub)
- asks: OQ-178, OQ-182, the v3 review (and v2 l.292), pardo2018cone's Theorem B.3, whether to exempt the two cited rows from 'every ledger row closed'
- not dispatched: T-egf-ablation-loss-buffer (GPU held by a vLLM process); T-egf-v3-package (waits on OQ-178 and OQ-182)
- next: T-egf-reaudit-rest; the pilot's report; a literature check of the two-head construction before any claim about it

## 2026-12-23 09:46 · wave of 1 · T-egf-reaudit-rest; T-egf-alpha-head-pilot running
- rulings since the last entry: none about EGF
- T-egf-reaudit-rest (master): alpha-invariance, alpha-kozlov, loss-landscape-lean, sg-burger-cones, sg-certificates, sg-cited-bg-norm, sg-cited-cg, sg-estimator-torus, sg-r6-dense, sg-refute-sphere-plane, sg-refute-torus, sg-sphere-moments, sg-sphere-tests, sg-torus-fourier, spectral-gap-so3: no wrong theorem, no misquoted cited theorem, 61 wording edits, every last audit clean. Every file graduated on an audit with findings has now been re-audited
- false sentences found: C-79's finding and SYNTHESIS (not every pair of rotations of S^2 has Gelfand radius < 1; C-79's corrected text does not use it), kb 0053 (kappa = F_init/F_init(S) was missing), the eigencharacter criterion ('non-trivial' was missing)
- by-product: burger_real_coneUnion_iff, the cone-union form of Burger's lemma on R^2 holds iff |m m'| >= 1; source and proof in T-egf-sg-burger-cones/AUDIT-3 (followup), written by the auditor, so it needs a target and another auditor
- T-egf-alpha-head-pilot (repro, CPU): checkerboard complete, exact TV, seeds 0, 1, 2: free 0.166, 0.170, 0.184; edge-symmetric B = 0.5: 0.149, 0.403, 0.163; B = 2: 0.183, 0.195, 0.132; B = 8: 0.145, 0.221, 0.154; uniform 0.480, 0.472, 0.466. The verdict is the pre-registered rule's, not taken here; spirals running
- corrections: 1 found, 2 proved, 1 adopted, 78 applied, 0 reviewed; 3 superseded
- ledger: 14/16 rows closed (bucket A), unchanged
- v2: dd23fb9; repro: a1c112b
- gates: lean-egf ✓ (0 sorry), corrections ✓, roadmaps ✓, unit tests ✓, v2 not touched; hub at e1a23b58: RED on papers/ers-predictability, papers/ett, papers/sbierski-mghd, papers/sbierski-schwarzschild (and gate-tests, which re-runs papers-check): the live /ett-programme loop's integration of lean-causal and lean-lorentz, not reverted. Pushed up to e1a23b58
- commits: 5a2cd83b 9484300d 09fc9072 e1a23b58 (hub)
- asks: OQ-178, OQ-182, the v3 review (and v2 l.292), pardo2018cone's Theorem B.3, whether to exempt the two cited rows
- not dispatched: T-egf-ablation-loss-buffer (GPU held by a vLLM process); T-egf-v3-package (waits on OQ-178 and OQ-182)
- next: a planning run (the cone-union lemma; a literature check of the two-head construction)

## 2026-12-23 10:53 · planning run, then wave of 2 · T-egf-quant-heads-litreview, T-egf-sg-burger-cones-real; T-egf-alpha-head-pilot running
- rulings since the last entry: none about EGF
- planning run (fourth of 2026-12-23): the two targets below; no further Lean target is worth doing for the paper. The closer line pauses until a ruling or an experiment calls for it
- T-egf-quant-heads-litreview (planner): round 7 of references/egf-spectral-gap, 11 papers, SYNTHESIS Q13. One head: the family is brunswic2026universality's (Thm 8, 20; preprint, v1, withdrawn in v2 for an administrative reason). Two heads: the two legs are the oblivious routing of schapira2017oblivious on finite undirected graphs; exact flows without inverse moves follow by hand from lovasz2021flows Thm 4.11 under a one-sided gap on a standard Borel space. The memoryless two-function form with exactness and logarithmic length was not found, which is not a claim of novelty; OpenAlex limited the round and five older sources were not accessible
- its first version attributed to schapira2017oblivious a path length O(log n) on every graph: false, found by the audit (T-egf-quant-two-heads/AUDIT-3), corrected with nine lesser points; the prior-work paragraphs of TwoHeads, SourceHead, SourceHeadGeneral and ExactSteering are the auditor's texts, AUDIT-5 clean
- T-egf-sg-burger-cones-real (close): graduated as EGF.SpectralGap.BurgerConesReal, AUDIT-1 clean by an auditor other than the lemma's author. Completeness only
- corrections: 1 found, 2 proved, 1 adopted, 78 applied, 0 reviewed; 3 superseded
- ledger: 14/16 rows closed (bucket A), unchanged
- v2: dd23fb9; repro: a1c112b
- gates: lean-egf ✓ (9142 declarations, 74 modules, 0 sorry), corrections ✓, roadmaps ✓, unit tests ✓, v2 not touched; hub at c98226ea: RED on papers/ers-predictability, papers/sbierski-mghd, papers/sbierski-schwarzschild (and gate-tests, which re-runs papers-check): ledgers stale against the live /ett-programme loop's uncommitted work in lean-causal, not reverted
- commits: 575c43c7 d4cdbc0e a78c224d 6fdd3b4a c98226ea (hub)
- asks: OQ-178, OQ-182, the v3 review (and v2 l.292), pardo2018cone's Theorem B.3, whether to exempt the two cited rows, whether brunswic2026universality may be cited, whether the head results are meant for a follow-up
- not dispatched: T-egf-ablation-loss-buffer (GPU held by a vLLM process); T-egf-v3-package (waits on OQ-178 and OQ-182)
- next: the report of T-egf-alpha-head-pilot; then only rulings and the GPU

## 2026-12-23 17:41 · CPU experiments · T-egf-alpha-head-pilot, T-egf-alpha-policy-diagnostic; T-egf-alpha-source-head-pilot running
- rulings since the last entry: none about EGF
- T-egf-alpha-head-pilot (repro, 0f064b6): checkerboard, 3 seeds, by the committed rule: no difference beyond seed noise in exact TV and NLL between the edge-symmetric heads (B = 0.5, 2, 8) and the free head; E tau lower for B = 0.5, higher for B = 8; uniform weights worse. One seed of B = 0.5 stayed near the zero flow until about step 9000. Two spirals: one seed, no verdict. Not equivalence, and nothing at 4x128
- T-egf-alpha-policy-diagnostic (repro, 39439d2, ad51224): 150 checkpoints, grid estimates. No run steers by the pre-registered (sufficient) test. S^2 flows take 8.6 to 96.5 steps where the source head for the same density needs 3.3 to 17.3; on T^2 the free heads are near the least length and nearly deterministic, their invariant density mostly unresolved. Its validation ran before its pre-registration commit, as its report states
- planning run (fifth of 2026-12-23): T-egf-alpha-source-head-pilot moved to S^2 (six pi/4 rotations, a mixture of four von Mises-Fisher laws), one primary comparison; T-egf-alpha-head and T-egf-loss-landscape-measure amended
- for v3, a suggestion: do not imply that trained T^2 policies visibly satisfy the ergodicity or gap assumptions
- corrections: 1 found, 2 proved, 1 adopted, 78 applied, 0 reviewed; 3 superseded
- ledger: 14/16 rows closed (bucket A), unchanged
- v2: dd23fb9; repro: ad51224
- gates: roadmaps ✓, corrections ✓; no Lean, ledger or v2 change since c98226ea, so no hub gate was run for this entry
- commits: c43f06be 2dae19bf 824dff18 2abaf646 f99b67de (hub) · d9cb709 7f4d9ee 0f064b6 39439d2 ad51224 (repro)
- asks: OQ-178, OQ-182, the v3 review (and v2 l.292), pardo2018cone's Theorem B.3, the two cited rows, whether brunswic2026universality may be cited, whether the head results are meant for a follow-up; the GPU
- next: the report of T-egf-alpha-source-head-pilot; after it only rulings and the GPU

## 2026-12-23 23:32 · T-egf-alpha-source-head-pilot; the loop stops
- rulings since the last entry: none about EGF
- T-egf-alpha-source-head-pilot (repro, pre-registration f5cce49, results 797e90d): INCONCLUSIVE by the committed rule. S^2, 2x64, 20000 steps: 2 comparable pairs of the source head against the free forward head where 3 are needed (S missed TV 0.30 on seed 1, 0.303); E tau 6.10, 6.01, 5.90 against 5.24, 6.27, 8.44. The free reversed arm did not fit the 8 h. T-egf-alpha-head keeps its source-head arm, with two needs noted: the free reversed arm, and an arm matched in parameters
- corrections: 1 found, 2 proved, 1 adopted, 78 applied, 0 reviewed; 3 superseded
- ledger: 14/16 rows closed (bucket A), unchanged
- v2: dd23fb9; repro: 797e90d
- gates: roadmaps ✓, corrections ✓, unit tests ✓; no Lean, ledger or v2 change since c98226ea, so no hub gate was run for this entry
- commits: 20efe159 6e55f723 (hub) · f5cce49 279a0f1 b37733a a6d834a a4c12fd 797e90d (repro)
- asks: OQ-178, OQ-182, the v3 review (and v2 l.292), pardo2018cone's Theorem B.3, whether to exempt the two cited rows, whether brunswic2026universality may be cited, whether the head results are meant for a follow-up; the GPU
- why it stops: T-egf-v3-package waits on OQ-178 and OQ-182; T-egf-ablation-loss-buffer, T-egf-alpha-head, T-egf-loss-landscape-measure and T-egf-torus-dim need the GPU, held by a vLLM process; no Lean target is worth doing for the paper (fourth planning run of 2026-12-23)
- to restart: /loop /egf-programme, after a ruling or once the GPU is free
