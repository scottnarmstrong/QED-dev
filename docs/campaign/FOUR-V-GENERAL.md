# Four loops, general theorems for group V

## What is proved

- **Existence and uniqueness.** The four-loop vertex diagrams with one open electron line and no
  closed electron loop, together with their on-shell counterterms, give a unique real coefficient
  of $(\alpha/\pi)^4$ in the electron's magnetic anomaly. The coefficient uses the prescribed
  order of regulator removal. [Existence](../../QED/FourLoop/GroupV/GroupExists.lean) ·
  [Uniqueness](../../QED/FourLoop/GroupV/Allocation.lean)
- **The six sets.** Each set's regulated integral has a unique real limit as the photon mass goes
  to zero and the photon cutoff goes to infinity jointly. Each limit is also the limit of a finite
  sum of dimensionally regularized integrals as the dimension approaches four through irrational
  values above four. The six coefficients add up to the group coefficient.
  [Set limits](../../QED/FourLoop/GroupV/SetLimits.lean) ·
  [The sum](../../QED/FourLoop/GroupV/Link/WholeGroup.lean)
- **Removing sets.** Removing set 3 leaves a contribution equal to the sum of the other five
  coefficients. All graphs with a counterterm at the external vertex remain in that selection.
  Removing set 1 as well gives the sum for sets 2, 4, 5 and 6. The labelled photon words with a
  marked vertex are counted by set. Dividing by the number of labellings gives the computed
  bare counts of 518 for the group and 478 outside set 3.
  [Other five sets](../../QED/FourLoop/GroupV/OtherFiveSets.lean) ·
  [Remaining sets](../../QED/FourLoop/GroupV/RemainingSets.lean) ·
  [Word count](../../QED/FourLoop/GroupV/WordCount.lean)
- **The full four-loop sum.** Given the stated coefficients for the other groups, adding the
  group V coefficient gives the full four-loop coefficient.
  [Four-loop sum](../../QED/FourLoop/GroupV/GroupSum.lean)
- **General estimates.** The endpoint theorems give joint dimension and momentum limits at the
  mass shell and bounds for derivatives with respect to the logarithm of the distance from the
  mass shell. The far bounds require the joint limits as hypotheses. The two-row estimate combines
  supplied real endpoint enclosures and accounts for roundoff in the stored weights.
  [Mass shell](../../QED/FourLoop/Ends/SquareShell.lean) ·
  [Far bounds](../../QED/FourLoop/Ends/SquareFar.lean) ·
  [Row estimate](../../QED/FourLoop/Passage/RowToRealLimit.lean)

## Numerical scope

The numerical coefficients of the 478 diagrams together and of group V remain open.
The error estimates for those coefficients require supplied enclosures. The existing
[set 3 enclosure](FOUR-V-SET3-AUDIT.md) covers its 40 diagrams.

## Audit and compilation

The audit confirmed the statements and proofs and requested comment corrections. The revised
comments give the external counterterm factor, the premises for subtracting a selection, and the
domains and hypotheses of the endpoint bounds. The statements and proofs agree byte for byte
with the audited version outside comments. All 29 retained files compiled from source without
warnings, and the theorem checks found only the standard axioms. The focused build used
**0.158 processor-hours** measured with the base dependencies already compiled.
