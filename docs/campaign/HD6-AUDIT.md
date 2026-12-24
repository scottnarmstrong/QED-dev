# (HD6) refute-first audit

Independent agent audit of 2026-12-24, recorded as delivered. It is not a seal and not author approval.
The two documentation findings (1, 2) were addressed in the commit that added this file.

Audited proof sources: commit 8f0226c. HEAD moved to d1487df during the audit (another session, two files under docs/ only; QED/ unchanged).

**Verdict: PASS WITH NOTES.** The refutation attempts failed. No blocker.

## Findings
Blockers: none.

Should fix
1. README.md:73 - HQ block is stale. It says 4802 files / 1,384,203 lines; the tracked tree has 4849 / 1,392,736. `scripts/update_hq.py --check` fails; AGENTS.md requires it to pass before committing.
2. docs/campaign/STATUS.md:11 - still lists D9, heavy-loop decay and final assembly as open. Update with the seal.

Notes
3. The audit brief (item 5) calls set (d) "vacuum polarization insertions". The frozen docs define it as light-by-light: external photon on the loop, three photons to the open line (QED/Frozen/ThreeLoop/IsSetD.lean:20, A1SixSetD.lean:15). The files are consistent; the brief is wrong. I compared with the light-by-light value.
4. QED/ChainProof/SetDRegLimit.lean:28 - the only theorem of this module is used nowhere and no module imports it; superseded by regLimitPV_sdPauliValue (SetDDecay.lean:187).
5. Unused by the headline: ainf_logLipschitz_decay (SetDDecay.lean:178), HeavyDecay.exists_logLipschitz (SetDDecayBasic.lean:99, used only by the former), domAct_mul_comm (SetDDomHolo.lean:149).
6. Near-duplicate private lemma value_scalar: SetDDomChain.lean:52 and SetDDomReduce.lean:112.
7. The candidate is not yet the anchor: the frozen file still has `by sorry` and the provider QED/Provider/ThreeLoop/VertexSetDPauliLimit.lean is a stub. Sealing is still to do.

## Checked by machine
- Statement: the two types are equal as elaborated expressions, and binder names and binder kinds agree up to macro scopes. The two theorems are also `rfl`-equal. Source text is the same.
- Trust: traversal of all 121,028 transitive constants (types and values, 2051 QED modules). Only propext, Classical.choice, Quot.sound; no sorryAx, no opaque QED constant, no implemented_by/extern/csimp on a QED constant used. No use of the HD6 anchor, HE6 or H6. Every frozen theorem used has a sorry-free proof. Provider theorems are reached; all are proved.
- New modules: no macro, notation, syntax, elab, simproc, set_option or native_decide; three instances, all on local types; no declaration outside namespace QED.
- Frozen-anchor guard OK; no change under QED/Frozen or QED/Provider since 9a2ed7b.
- Non-vacuity (NonVac.lean, standard axioms): for e = m = 1 and every eta > 0 there are parameters, counterterms, on-shell momenta, a vertex limit V and a form-factor pair F satisfying the hypotheses, with the normalized F2 within eta of a1SixSetD. In particular an instance with F2 != 0, so the value is not a junk 0.
- Kernel recheck: all 293 theorem/definition declarations of SetDDecay*, SetDRegLimit, SetDIdent*, SetDHeadline re-added to the kernel, 0 failures. All 29 SetDDom* files and SetDHeadline recompiled from source, exit 0, no warnings.
- Oleans: none missing or older than its source over the 2708 modules in the import closure (by modification time).
- Numerics (mpmath, 40 digits): a1SixSetD = 0.37100529210722084082. Comparison: 0.371005293 (Jegerlehner-Nyffeler eq. (82), as quoted in the frozen docstring; also my memory of Laporta-Remiddi 1991). I did not open the paper. Total a1SixLR = 1.181241456587, the known value (memory).
- Format: no line over 100 characters, longest new file 394 lines, module header and module doc in all 47 files.

## Checked by reading
- Frozen: statement, IsSetD, a1SixSetD, familyVertex, selectedPart, contractionValue, joint energy-first integral, renormalization conditions, form-factor predicate. The value is 0 on non-integrable data, but the sealed (HD0) asserts integrability for this set, and the non-vacuity result excludes a zero value.
- RegLimitPV and FixedLink: right quantifier order; M1 != M2 follows from the Pauli-Villars conditions, so pvC1, pvC2 do not divide by zero.
- sdPauliValue (Pauli-Villars combination), Ainf (massless photon value), sdMergedIntegrand: linked at both ends by theorems (fixedLink_setD, tendsto_sdPauliFlavour, ainf_one_eq_merged, ainf_eq_a1SixSetD). No hypothesis is left at the headline; SdMergedDominated is discharged by sdMerged_dominated.
- Certificates: domCheck_merged and domCheck_mirror are stated on sdMergedNumerator itself, the numerator in sdMergedIntegrand; the density identity is `rfl`.
- Regularity: decay carries HasDerivAt eventually, so `deriv Ainf` is not junk; the merged integral uses a proved integrable majorant.

## Not checked
- No independent numerical integration of the diagrams or of the merged integral; the numerics test only the closed form.
- Not every proof in the 47 modules was read line by line; for those I rely on the kernel.
- The pre-existing chain (before 9a2ed7b) was covered by the axiom traversal, not recompiled or reread.
- No full `lake build`, Comparator or external checker run. A1SixSetDBounds.olean is not built locally, so I used the library bound a1SixSetD_bounds_link instead.
- My attempt to re-add SetDDom* declarations to the kernel from an importing file did not finish: it stalled on euler_sound._f and lower_sound._f in SetDDomRun, at 7-8 GB, and I stopped it. The cause is not established. The same file compiles from source in about 4 s, which includes its kernel check.

## Addendum, 2026-12-24 (orchestrator, after the audit)
These checks were run by the session that assembled the candidate, not by the independent auditor.
- Full default `lake build` at commit c083143: exit 0, 8297 jobs, no errors. Incremental: modules already built on this machine were reused. All modules under `QED/` have an olean. The only `sorry` warnings are the three draft anchors (HD6, HE6, H6). Commits after c083143 change only `docs/`.
- Frozen statement hashes: 279 of 279 anchors match `abi_sha256` in `QED/Frozen/manifest.json`. This used a read-only script with the hash recipe of `scripts/frozen_abi.py`; `frozen_abi.py --check` itself was not run.
- Still not run: Comparator, external checkers.
