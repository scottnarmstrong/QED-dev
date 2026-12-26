# Four loops, first 55 diagrams: audit and checks

Record of 2026-12-26. The statement was audited by one independent agent reader who had no part in the proofs. This is not a
refereed review by people.

**Origin.** The proofs were written by an AI agent in a separate working study. The import closure of the result, 1,588 modules, was
copied into `QED/FourLoop/` by a script that changed only file locations and import lines, and removed one line break in
`SlopePower.lean`. [provenance.tsv](../../scripts/numerics/four_loop/provenance.tsv) lists every module with the hash of its original.

## What is proved

The theorems are in [FiftyFiveBase.lean](../../QED/FourLoop/Results/FiftyFiveBase.lean) and
[FiftyFiveResidual.lean](../../QED/FourLoop/Results/FiftyFiveResidual.lean), namespace `QED.OrderNine.FiftyFive`.
`fifty_five` has no hypotheses. Some of the others assume $e\neq0$, $m>0$ and the standard assignment of counterterm parts (`ready`), which `arranged` proves for the scheme used.

- **Split** (`fifty_five`). With all regulators in place, the sum of all one-particle-irreducible vertex diagrams of order e⁹ is exactly
  the part of the groups I(a), I(b), II(a), II(c), with counterterms, plus a remainder.
- **Limit** (`fifty_five`, `value`, `unique`). When the regulators are removed, in the same order of limits as at three loops, the contribution
  256π⁸F₂/e⁸ of that part tends to one number, `coefficient`.
- **Number** (`interval`). −0.477732267266949 < `coefficient` < −0.477732267266946.
- **Remainder** (`window`, `exact`). The four-loop coefficient is A exactly when the remainder has the coefficient A − `coefficient`.
- **Count** (`size`, `four_loop_census`). The four groups have 1 + 6 + 36 + 12 = 55 diagrams. The model has 1,323 diagrams of this order, of
  which 891 have no closed electron loop with an odd number of photons.

**Not claimed.** The theorems do not say that the complete four-loop coefficient exists, or that the other 836 diagrams have a value. No four-loop
statement is frozen yet.

| Group | Diagrams | Proved value, to the digits shown | Published (arXiv:1205.5368, Table I) |
| --- | ---: | ---: | ---: |
| I(a) | 1 | 0.00087686585889 | 0.000876865 |
| I(b) | 6 | 0.0153252829020 | 0.01532520(37) |
| II(a) | 36 | −0.4204822625090 | −0.420476(11) |
| II(c) | 12 | −0.0734521535189 | −0.0734458(54) |

The published values are a comparison, not an input.

## Verdict of the statement audit: pass, with notes

- **Form.** The four-loop target `OrderNine.Target` is the approved three-loop statement one order up: vertex order 9 instead of 7, counterterms through
  e⁶ instead of e⁴, factor 256π⁸/e⁸ instead of 64π⁶/e⁶. Lean confirms the equivalence with a statement written out in the form of (H₆).
- **Not empty.** The existence of the counterterms is a theorem without hypotheses (`available`). No premise beyond the model was found.
- **Independent numbers.** An integral over a published two-loop kernel (arXiv:2112.05704), which knows nothing of our tables, reproduces the four values to about 13 decimals.

| No. | Severity | Note | State |
| --- | --- | --- | --- |
| 1 | medium | For II(a), II(c) and part of I(b) the group of a diagram is an entry of a generated table. No Lean theorem states that these are exactly the diagrams of that shape. The auditor recomputed the group of every row from its graph by a separate script: all labels of the 55 diagrams and their counterterm rows are right | open |
| 2 | medium | Parts of the counterterms of group V are assigned to II(a) and II(c) by explicit formulas. No Lean theorem states that they are the on-shell shares, as `IsVPShareOnShell` does at three loops. They agree with the published definition (hep-ph/0507249) | open |
| 3 | low | `fifty_five` alone does not mention the existence of counterterms, uniqueness or the number 55; these are in `available`, `unique` and `size` | quote them together |
| 4 | low | In the remainder, the parts called I(c), I(d), III and V are not the published groups one by one; only their sum has a meaning | stated here |

None of the notes makes a theorem false or empty. Notes 1 and 2 should be closed before a four-loop statement is frozen.

## Checks of the repository version

- **Build.** All 1,588 modules compile on the current library without errors or warnings.
- **Axioms.** A walk through all 166,258 constants of `QED/FourLoop/` (140,305 theorems) and everything they depend on finds only `propext`, `Classical.choice` and
  `Quot.sound`, and no theorem without a proof.
- **External checker.** nanoda, which does not use the Lean kernel, accepts the theorems named above with all their dependencies: 244,257 declarations, no
  error. It ran before the line break was removed; the terms are the same.
- **Guards.** The frozen-anchor guard and the module check pass.
- **Generated files.** 278 of the modules are generated. [regenerate.py](../../scripts/numerics/four_loop/regenerate.py) reproduces all of them byte for byte.

Not checked: the proofs were not read line by line.
