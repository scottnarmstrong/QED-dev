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

**Not claimed.** The theorems do not say that the complete four-loop coefficient exists, or that the other 836 diagrams have a value. The complete
four-loop goal is frozen as a definition only (D-77).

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
| 1 | medium | For II(a), II(c) and part of I(b) the group of a diagram is an entry of a generated table. No Lean theorem states that these are exactly the diagrams of that shape. The auditor recomputed the group of every row from its graph by a separate script: all labels of the 55 diagrams and their counterterm rows are right | closed, see below |
| 2 | medium | Parts of the counterterms of group V are assigned to II(a) and II(c) by explicit formulas. No Lean theorem states that they are the on-shell shares, as `IsVPShareOnShell` does at three loops. They agree with the published definition (hep-ph/0507249) | closed, see below |
| 3 | low | `fifty_five` alone does not mention the existence of counterterms, uniqueness or the number 55; these are in `available`, `unique` and `size` | quote them together |
| 4 | low | In the remainder, the parts called I(c), I(d), III and V are not the published groups one by one; only their sum has a meaning | stated here |

None of the notes makes a theorem false or empty.

## Notes 1 and 2 are closed: one theorem per group

Added later on 2026-12-26 (D-76): 58 new files in `QED/FourLoop/`, no change to the files audited above.

- **Group labels** ([IsSetIIa.lean](../../QED/Frozen/FourLoop/IsSetIIa.lean), [Labels.lean](../../QED/FourLoop/Groups/Labels.lean)). `IsSetIIa`, `IsSetIIc` and
  `IsSetIb` define the groups by the shape of the graph alone. A one-particle-irreducible graph of order e⁹ has the label II(a), II(c) or I(b) exactly
  when it has that shape. The groups have 36, 12 and 6 diagrams up to the numbering of the vertices (`card_IIa`, `card_IIc`, `card_Ib`).
- **Counterterm shares** ([IsTwoLoopVPShareOnShell.lean](../../QED/Frozen/FourLoop/IsTwoLoopVPShareOnShell.lean), [Existence.lean](../../QED/FourLoop/Shares/Existence.lean),
  [PortionA.lean](../../QED/FourLoop/Shares/PortionA.lean), [PortionC.lean](../../QED/FourLoop/Shares/PortionC.lean)). The shares of II(a) and II(c) are defined by the on-shell
  conditions of order e⁶ and e⁷, as `IsVPShareOnShell` does one order lower. Each share exists, is unique, and equals the formula used in the proofs.
- **One theorem per group** ([frozen statements](../../QED/Frozen/FourLoop), [GroupCoefficients.lean](../../QED/FourLoop/Results/GroupCoefficients.lean)).
  `isOrderNineLimit_Ia`, `isOrderNineLimit_Ib`, `isOrderNineShareLimit_IIa` and `isOrderNineShareLimit_IIc` have the form of the approved three-loop theorem for set (c).
  Each coefficient is the only number for which its theorem holds, and
  `coefficient_intervals` bounds all four and their sum.

Three independent agent readers, with no part in the proofs, audited the shapes, the shares and the final statements. All three verdicts are pass, with notes. The false
sentence and the unclear docstrings that they found are corrected, and the coefficients were rewritten afterwards as they advised, with proofs that they equal the audited
constants. What the readers did independently of our proofs:

- a list of all 4,264 graph classes of this order, with the groups rebuilt from the published definition: the shapes select exactly the right ones;
- the shares computed at other regulator values: agreement to 4·10⁻¹² for II(a) and 8·10⁻¹⁴ for II(c);
- the four coefficients by quadrature, to at least 34 decimals, and against Laporta (arXiv:1704.06996, Table 2): agreement in all printed digits. He
  splits II(a) and II(c) into two sets each; the reader matched these pairs by their sums;
- wrong versions of the definitions and statements, which the checks reject.

One difference from three loops is deliberate. In the definition of the shares, the tree graph is the one with a single vertex. The three-loop wording, "no `gauge` vertex", would
admit one wrong graph at order e⁶; at the three-loop orders the two wordings select the same graphs.

## Checks of the repository version

- **Build.** All 1,588 modules compile on the current library without errors or warnings.
- **Axioms.** A walk through all 166,258 constants of `QED/FourLoop/` (140,305 theorems) and everything they depend on finds only `propext`, `Classical.choice` and
  `Quot.sound`, and no theorem without a proof.
- **External checker.** nanoda, which does not use the Lean kernel, accepts the theorems named above with all their dependencies: 244,257 declarations, no
  error. It ran before the line break was removed; the terms are the same.
- **Guards.** The frozen-anchor guard and the module check pass.
- **Generated files.** 278 of the modules are generated. [regenerate.py](../../scripts/numerics/four_loop/regenerate.py) reproduces all of them byte for byte.

**With the later files.** At the merge of D-76, `QED/FourLoop/` had 1,646 modules. The full project build (11,737 jobs) has no errors or warnings, the axiom walk covers 169,524 constants
(143,257 theorems) with the same result, and the guards pass.

**After the freeze (D-77).** The definitions and limit theorems moved to `QED/Frozen/FourLoop/` with unchanged Lean code: Lean prints them identically in full detail, apart from the
names of generated auxiliary proofs. An independent agent reader audited the freeze: pass, with notes on wording, which are repaired. The full build (11,774 jobs) and the guard (317 anchors) pass, and the guard rejects a manifest with a changed hash.

**External checker on the frozen theorems.** On 2026-12-26 nanoda also accepted the eight frozen theorems, as they are at `95ddea1a`, with all their dependencies: 258,798 declarations
(213,632 theorems), no error, only `propext`, `Classical.choice` and `Quot.sound`. The same run covers the uniqueness of the four coefficients (`coefficient_Ia_iff` and the three analogous theorems),
`coefficient_intervals`, the counts of diagrams (`card_Ib`, `card_IIa`, `card_IIc`, `card_levelTwoInsertion`), `amplitude_shapes`, the existence and uniqueness of the on-shell
shares and their equality with the explicit formulas, and `isOrderNineCoefficient_iff_target`. That last theorem only identifies two forms of the goal; the goal is not proved.

Not checked: the proofs were not read line by line.
