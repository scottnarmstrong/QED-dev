# (HE₆) working status

Branch `he6`, created 2026-12-23 from `hd6-local` at `9238001`. Launch prompt:
[HE6-LAUNCH.md](HE6-LAUNCH.md). This file records what is running and what has landed on `he6`.
It is not a proof record: a master or a family counts only when its target theorem is proved,
rebuilt and its axioms checked.

## Setup (2026-12-23)

- Machine: 64 cores (128 threads), 251 GB RAM, no other load. Total Lean memory capped at 170 GB.
- No earlier worktrees, workers, landing pipeline or `plans/` notes were found on this machine, so
  `SETE-OUTLOOK.md` and `sete-notes/`, which the decisions cite, were not available. No partial
  `d9-dom` or `sete-e6p0` work was found.
- Mathlib at the pinned commit was copied from a local build (D-3); no rebuild.
- At `main` (`9a2ed7b`) the frozen-anchor guard and the HQ check pass. At `9238001` the HQ check was
  stale: Lean files had been added on `hd6-local` without refreshing the counts. Refreshed on `he6`.

## Packets

| Packet | Target | State |
| --- | --- | --- |
| A0 | concrete `SetEMasters`, identified with the certificate integrals | **done**: `setEPhysicalMasters`; I₆ and I₇ are proved to be continuations of their own convergent integrals. `tendsto_setECombination_physical_of_I1` (`SetEMastersPhysicalRemaining.lean`) gives the set (e) value **conditionally** on one input: A1 |
| A3 | `deriv setDI3F 0 = setEI3F1` | **proved**: `deriv_setDI3F_zero`, `hasTruncLaurent_setDMasterI3_setE` (`SetEMastersI3P1Final.lean`), no hypotheses, standard axioms, rebuilt by the orchestrator |
| A4, first coefficient | `iteratedDeriv 1 i4PInt 0 = i4P1` | **proved**: `iteratedDeriv_one_i4PInt_zero` (`SetEMastersI4PlanP1Value.lean`), no hypotheses, standard axioms, rebuilt by the orchestrator |
| A4, second coefficient | `iteratedDeriv 2 i4PInt 0 / 2 = i4P2` | **proved**: `iteratedDeriv_two_i4PInt_zero` (`SetEMastersI4P2RayValue.lean`), no hypotheses, standard axioms, compiled from source by the orchestrator. With it `hasTruncLaurent_setEMasterI4` gives the full expansion of I₄. Sizing notes: [SETE-I4-SIZING.md](SETE-I4-SIZING.md). `SetEMastersI4P2RayPrimitiveCheck.lean` takes about 190 s and 19 GB to compile |
| A7a | `deriv setEI7F 0 = setEI7F1` | **proved**: `deriv_setEI7F_zero` (`SetEMastersI7FibFinal.lean`), no hypotheses, standard axioms, compiled from source by the orchestrator. Uses the moving-letter library; five kernel checks of whole sums. Offline route: [SETE-I7-ROUTES.md](SETE-I7-ROUTES.md) |
| A1 | `i1PInt 0 = setELaurentI1 0` | **open: the only master input left; no complete route yet**. Main line, running offline: the Laporta-Remiddi 1995 route by cuts (A1c) and by a real parametric spectral form (A1d), which check each other. Fallback: the parametric route with its last integral split in two charts (A1b), viable in principle but costly (golden-ratio constants in the parts, one correction term not computed). The main line is confirmed numerically: the cuts reproduce the vertex to 11-13 digits, and the outer integrals give the target to about 10 digits. The key function H1 in closed form is still open. Report: [SETE-I1-ROUTES.md](SETE-I1-ROUTES.md) |
| Integrator | reflective evaluator, tested on `i4_integral_p1_hpl_density` | **done**: `HplCert.integral_eq` (`QED/Polylog/HPLCert.lean`), four tests to weight 5. On I₄ about 3-4 times smaller and faster than the hand proofs. Use it for new one-variable HPL integrals; no retrofit of A3 or A7a, and the open A4 identities have moving letters, which it does not cover |
| Moving-letter library | words whose letters are rational functions of a parameter, for A7a | **main theorem proved**: `MwordFamily.expand_eq` (`QED/Polylog/MovingWordFamily.lean`), which turns a whole sum of words into its collected form by one kernel check; standard axioms, compiled from source by the orchestrator, tested on one I₇ object. Integration over (0,∞) is **proved** (`mword_integral`, `MwordSum.integral` in `MovingWordIntegral.lean`). The constants are proved in `MovingWordConst.lean` |
| Track B | route K inventory for the ten families | updated 2026-12-24 with the margin study: [SETE-ROUTEK-INVENTORY.md](SETE-ROUTEK-INVENTORY.md). Two points to settle before any family is released: the 60 forest terms with a soft subtraction have no counterterm graph, and no packet owns the limits `hmodel` and `hDR`. The author approved nested-forest subtraction, the first fallback of D-67, on 2026-12-23 (recorded as D-67.5). The hold on the per-family packets stands |
| P1 | regulator-limit assembly | `a1SixSetE_eq` **proved**. `isFormFactorPair_vertexSetE_pauli_limit_of_families` (`SetEAssemblyLimit.lean`) gives the (HE₆) conclusion **conditionally**; its hypotheses `hfix`, `hmodel`, `hDR`, `hres`, `hasm`, `hM` are the open inputs on route K |
| P2 | mirror symmetry of the set (e) vertex | **proved**: `chargeConj_familyVertex_setE`, `isMirrorRel_setE` (`SetEMirror.lean`) |
| P3 | enumeration of the set (e) graphs | **proved**: 122 classes (50 diagrams, 71 counterterm graphs, one tree), complete and unique (`existsUnique_rep_setE`); the vertex is their sum with coefficient one, at any parameters (`familyVertex_setE_eq_classes`, `SetEEnumVertex.lean`) |
| P6 | jet value as the averaged projected trace; normalization | **proved** (generic glue): `tendsto_pauliAtCanonical_of_covariant_jet` (`SetEJetTraceCov.lean`). A family must supply little-group covariance of the vertex at rest, cyclic covariance of the jet, and boost covariance of the diagonal vertex. Normalization: [SETE-NORMALIZATION.md](SETE-NORMALIZATION.md), offline only, three-loop factor inferred |
| P8 | the no-loop remainder splits its level-1 value over the inner two-loop classes | **proved**: `exists_split`, `splitExists_reg` (`SetESplitMain.lean`), no limit assumed. The share of a family depends on the graph as well as the family, which corrects the inventory draft |
| P9 | the sum over graph classes becomes the sum over the ten families; the fixed link | **done**. `fixedLinkE_of_familyLinks` (`SetEFixedMain.lean`): `FixedLinkE` from the ten `FamilyFixedLink P₀ f (a f)` alone. `isFormFactorPair_vertexSetE_pauli_limit_of_physicalMasters` (`SetEFixedPhysical.lean`): the (HE₆) conclusion, **conditional** on the ten family statements, `hmodel`, `hDR`, `hres`, `hasm` and the one open master input (A1) |
| Graphs with only `fermionCt` counterterms | limits and covariance of the 27 graphs `seTwoF`, `seOneFF` | **proved** (`SetECtLine*.lean`). With `covFamily_famVertex_of_diagrams`, the covariance half of every family statement needs only its five diagrams |
| P10 | counterterm numerators for the 71 counterterm graphs | **integrand identities at d = 4 proved** for all seven class groups (`SetECtNum.lean`: `seCtTwoG_sum`, `seCtTwoF_sum`, `seCtOneGG_sum`, `seCtOneGF_sum`, `seCtOneFF_sum`, `seCtOneF_sum`, `seCtOneG_sum`), assuming only nonzero denominators. **The link to the graphs is proved for all 71** (`SetECtNumLink*.lean`: `link_*`, `value_*`): the projected integrand of each graph at ε = 0, away from vanishing denominators, equals its numerator with exact sign and prefactor, with δ₁, δ₂, δm independent. **Open:** exchanging the projection and the limits with the loop integral; that the projection used is the symmetric jet of the limit vertex; the counterterm values and the sum over masters are checked offline only: the 71 graphs account exactly for the I₁₅, I₁₆, I₁₈ difference, taking δ₁ = δ₂ ([SETE-COUNTERTERMS.md](SETE-COUNTERTERMS.md)). Uses the generic trace checker of P4 (`SetETraceCheck*.lean`, at `b011d82`). P4's `SetETraceF3hData.lean` was left out because of the hold: restore it when `he6-p4` is merged |
| P4 pilot | f3h: d = 4 trace numerators equal the certificate target, by a kernel checker | **on hold** (Scott, 2026-12-24); partial work on branch `he6-p4`, not merged |
| P5 pilot | f3h: bridge from the certificate masters to the LR96 masters | `f3h_bridge_of_den` (`SetEBridgeF3h.lean`) **proved for abstract values**, assuming the IBP, zero-sector and symmetry relations and the cross-family identities `f3hCrossHold`; the momentum substitutions behind the latter are kernel-checked on the integrands. The other bridges are estimated at about 800 lines: [SETE-BRIDGE-COSTS.md](SETE-BRIDGE-COSTS.md) |
| P5, other families | bridges for a, b, d, g, i, e, f | **on hold** (Scott, 2026-12-24, replacing the approval of 2026-12-23); partial work on branch `he6-p5`, not merged |
| P4, other families | | **on hold** |
| f3c value function | continued integrals of the family f3c with the relations the I₆ and I₇ certificates use | **proved** (`QED/DimReg/F3cJet*.lean`, `QED/ThreeLoopE/SetEF3cVal*.lean`) |
| f3c low masters | I₁₀ and I₁₇ as values of the family f3c | **proved**; the value function supplies the unit-value hypotheses |
| A6 | `I6Rel setEI6F` for the A0 masters | **proved**: `setEPhysicalMasters_I6Rel` (`SetEMastersI6Rel.lean`), no hypotheses. Hence `hasTruncLaurent_setEMasterI6`: I₆ is done |
| A7b | `I7Rel setEI7F` for the A0 masters | **proved**: `setEPhysicalMasters_I7Rel` (`SetEMastersI7Rel.lean`), no hypotheses. I₇ now needs only A7a |
| Pilot family | f3j, recommended by [SETE-E6P0.md](SETE-E6P0.md) | **on hold** until `SETE-RESIDUAL.md` is on `hd6-local` and Scott releases it |
