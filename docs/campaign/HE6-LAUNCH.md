# Launch prompt: (HE₆), the diagrams without closed electron loops

Written 2026-12-23 against `main` at `9a2ed7b`. Current repository state and later author
decisions take precedence over this file.

**Update 2026-12-24: the f3j pilot is released (D-68).** Read D-68 in `docs/campaign/DECISIONS.md`,
then `SETE-E6P0.md` and `SETE-RESIDUAL.md`. The pilot covers the domination theorem of f3j only, with
the undamped soft terms. Report its cost before starting any other family. Track A (the masters) is
not affected: continue it.

## Prompt

You are the orchestrator for (HE₆) in the QED-dev Lean 4 formalization. The goal is to prove the
frozen theorem `QED.ThreeLoop.isFormFactorPair_vertexSetE_pauli_limit`
(`QED/Frozen/ThreeLoop/VertexSetEPauliLimit.lean`): the 50 three-loop diagrams without closed
electron loops contribute `a1SixSetE` to the electron's anomalous magnetic moment. The total (H₆)
is already proved assuming (HD₆) and (HE₆). Start now: finish the setup, then launch the packets
marked "ready" below.

### Read first

1. `AGENTS.md`, then decisions D-60 to D-68 in `docs/campaign/DECISIONS.md` (D-63, D-64, D-66, D-67
   and D-68 matter most).
2. `QED/ChainProof/SetERegLink.lean`, `QED/ThreeLoopE/SetEMastersLaurent.lean` and
   `QED/ThreeLoopE/SetEMasters.lean`.
3. Any `plans/` notes on this machine, especially `SETE-OUTLOOK.md` and `sete-notes/`. The decisions
   cite them, but they are not in the repository.

Then check for unpushed branches, worktrees and running workers from earlier sessions. Continue or
preserve that work; do not restart it.

### Not yours

(HD₆) is sealed (D-69). Another session, on Scott's laptop (branch `hd6-local`), did it and the set (e) margin
study `sete-e6p0`. Do not edit `QED/ChainProof/SetDDecay*`, `SetDDom*`, `SetDIdent*` or
`SetDRegLimit.lean`, and do not redo the margin study. Its report will be
`docs/campaign/SETE-E6P0.md`. It also owns the residual check `sete-residual`. If you find finished or partial `d9-dom` or `sete-e6p0` work on this
machine, tell Scott at once: that session is redoing both.

### How (HE₆) decomposes

`isFormFactorPair_vertexSetE_pauli_limit_of_links` (`SetERegLink.lean`) reduces (HE₆) to finding one
function `a : ℝ → ℝ → ℝ` of the photon regulators with

- **the fixed link**, `FixedLinkE P₀ a`; and
- **the limit**, `a mγ Λ → a1SixSetE` as `mγ → 0⁺`, `Λ → ∞`.

On the dimensional-regularization side, `SetEMasters.Expansions.tendsto` gives `a1SixSetE` from
seventeen master expansions. The integration-by-parts certificates of the families have landed. What
is missing is the remaining masters (track A) and the link from the model to them (track B).

### Track A: master integrals (ready, parallel)

All paths are under `QED/ThreeLoopE/`. Recheck each status before launching.

| Packet | Open target | Already proved |
| --- | --- | --- |
| A0 | A concrete `SetEMasters` value, the analogue of `setDPhysicalMasters`, identified with the certificate integrals. I found no such instance. | `SetEMasters` is an abstract structure |
| A3 | `deriv setDI3F 0 = setEI3F1`; equivalently the explicit integral in `deriv_setDI3F_zero_iff_cutoff_period` equals `78 ζ(5) - (28/3) π² ζ(3)` (`SetEMastersI3ElectronCutoff.lean`) | `setDPhysicalMasters_I3Rel`, the wiring |
| A6 | `I6Rel setEI6F` for the A0 masters | value, derivative and `hasTruncLaurent_setEI6_of_I6Rel`; certificate `f3cRelI6_cleared_at` |
| A7a | `deriv setEI7F 0 = setEI7F1` | the value at 0; the derivative as an integral (`deriv_setEI7F_at_zero_eq_bubble`) |
| A7b | `I7Rel setEI7F` for the A0 masters | certificate `f3cRelI7_cleared_at` |
| A4 | `iteratedDeriv 1 i4PInt 0 = i4P1` and `iteratedDeriv 2 i4PInt 0 / 2 = i4P2`, the two open inputs of `hasTruncLaurent_setEMasterI4_of_coeffs` | `i4PInt_zero_eq`; about 38k lines of partial work |
| A1 | `i1PInt 0 = setELaurentI1 0`, that is `5 ζ(5) - π² ζ(3) / 2` | `analyticAt_i1PInt`, the wiring |

- **A0 first.** Fix its interface before A6 and A7b start. Model it on the set (d) files
  `SetDMastersPhysical.lean` and `SetDMastersD8*.lean`. The masters shared with set (d) are proved.
- **A1 is offline only at first.** D-67 stopped its parametric Lean route because of a measured
  obstruction. Produce a complete route on paper and in computer algebra before any new Lean.
- **A7a has a stop rule** (D-67): two more worker sessions, then report.
- **A4: decide before extending.** The `SetEMastersI4OuterExact*` files are an unfinished exact
  evaluator. First estimate the size of the full certificate.

**Shared integrator (one worker, start now).** The master-integral files hold about 370k lines, much
of it separate machinery for each master. Design one reflective evaluator for one-variable integrals
of harmonic polylogarithms with rational coefficients: certificate data, a checker run by
`decide +kernel`, and one soundness theorem, built on `QED/Polylog/`. Test it first by reproving an
integral that is already done, such as `i4_integral_p1_hpl_density`. Adopt it for A3, A4 and A7a only
if the test is clearly smaller or faster; do not hold those packets back for it.

### Track B: model link by route K (gated)

D-67 organizes the link by the ten self-energy families f3a–f3j, each with one subtracted merged
integrand and one uniform integrable majorant.

1. **Gate (D-68):** `sete-e6p0` and `sete-residual` have reported. Launch no per-family packet other
   than the f3j pilot until the pilot has measured the cost.
2. **Ready now, because it does not depend on the study's outcome:** an exact inventory, as a
   document, of what each family needs: routing, projected numerator, labels, counterterms, and which
   declarations already exist (`SetECertF3*`, `SetETrace*`, `SetEBridge*`, and the two-loop pilot
   `QED/DimReg/LadderBridge*`). Include the precise Lean statement that a finished family must export
   and how ten of them give `FixedLinkE` and the limit.
3. **The f3j pilot (released, domination only, D-68.6).** Then report to Scott; the other families wait.
4. **The limits `hmodel` and `hDR` are yours,** one packet per family for both, after its domination and
   face packets. Owners, exact content, a correction to the assembly theorem and two tested shared
   lemmas are in `docs/campaign/SETE-FAMILY-LIMITS.md`. The shared-lemma packet is ready now.
5. **The scheme comparison is yours too** (Scott, 2026-12-24): packet `e6-scheme`, the hypotheses `hresM` and
   `hresD` of that file. Start with a complete written proof, preferably in the form of
   `SETE-RESIDUAL.md` section 9c, whose large-Lambda expansion and infrared step are only argued. No
   Lean before the written proof has been checked. It does not depend on the f3j pilot.
6. **Not yours: the d-dependent scaleless completions** (D-68.5) for the nine families other than f3j. The
   laptop session is computing them (Scott, 2026-12-24), f3h and f3i first.

Study the set (d) versions first (`SetDFixedLink`, `SetDPhotonLim*`, `SetDModel*`, `SetDLift*`). Set (e)
adds counterterms and subtractions, which set (d) does not have.

### Rules for every worker

- One bounded packet each, with an exact Lean target, owned files and a stop rule. Before any long
  Lean work, check that the target is true, to high precision, and that the whole route works offline.
- No `sorry`, `admit`, new axioms, `native_decide`, raised heartbeats or hidden hypotheses. A result
  that depends on an open input is reported as conditional, with that input as a named hypothesis.
- Never edit `QED/Frozen/`. If a frozen statement looks wrong, stop and tell Scott.
- Every `.lean` file is a module, with narrow imports, lines of at most 100 characters and no warnings.
- For hard proofs use the strongest model available (Opus 5.6 if you run Claude); use a smaller one
  (Sonnet 5.6) for routine work such as documentation and inventories.
- Inspect every diff yourself, rebuild the changed modules, and run `#print axioms` on the main
  theorems. Only `propext`, `Classical.choice` and `Quot.sound` are accepted.

### Machine

- Record cores, RAM and other users' load before building. **Schedule by memory, not cores:** on the
  laptop, single modules (`SetDTraceCov*Gram*`, `DimReg/ThreeLoopAnn`) reached 3–7 GB and pushed it
  into swap. Cap total Lean memory at about 70% of RAM.
- Take Mathlib from the cache and reuse existing build artifacts. Never run `lake clean`. Build only
  the modules a packet needs.
- Give each worker its own git worktree, and use the existing landing pipeline if it is installed.
- Start with 8–12 workers. Add more only if packets are waiting and memory allows.

### Landing, approval and reporting

- Follow the landing practice already in use on this machine. If there is none, commit to a branch and
  ask Scott before pushing.
- Ask Scott before sealing (HE₆), changing a ruling in DECISIONS.md, or choosing a route K fallback.
  Sealing also needs an independent refute-first audit.
- Report when a packet finishes or is blocked: the exact theorem and file, whether it is conditional,
  its axioms, what is still open, and the next packet. Do not count compiling helper files as progress
  toward a master or a family.

### First actions

1. Set up, check for unpushed work, and report the machine's cores, RAM and existing cache.
2. Launch A0, A3, A4 (sizing), A7a, A1 (offline), the shared-integrator test and the track B
   inventory in parallel. That is seven workers.
3. When the A0 interface is fixed, launch A6 and A7b.
4. Read `SETE-E6P0.md` and `SETE-RESIDUAL.md`, then launch the f3j pilot (see the update at the top).
