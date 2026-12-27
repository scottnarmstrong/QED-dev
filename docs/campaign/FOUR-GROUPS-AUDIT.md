# Four loops, groups I(c), I(d), III and IV(a): audit and checks

Record of 2026-12-26. Each group was audited by an independent agent reader who had no part in its proofs. This is not a refereed review by people.

| Group | Diagrams | What is proved | Theorems |
| --- | ---: | --- | --- |
| I(c) | 3 | exact formula and 51 decimals | [group theorem](../../QED/FourLoop/SetOneC/GroupTheorem.lean), [decimals](../../QED/FourLoop/SetOneC/Decimals.lean) |
| I(d) | 15 | exact formula, no decimals | [group theorem](../../QED/FourLoop/SetOneD/GroupTheoremFinal.lean) |
| III | 150 | exact formula, no decimals | [group theorem](../../QED/FourLoop/SetThree/GroupTheorem.lean) |
| IV(a) | 18 | exact formula, no decimals | [group theorem](../../QED/FourLoop/SetFour/GroupTheorem.lean) |

## What is proved

For each group: the diagrams, together with their counterterms, have a coefficient of (α/π)⁴ when the regulators are removed, in the same order of limits
as at three loops; the coefficient is given by an explicit integral; and there is no other coefficient. The theorems have no hypotheses.

- **I(c)** (`isOrderNinePartsLimit_Ic`, `coefficient_Ic_near`). Every coefficient A of the group satisfies
  |A − 0.0111309139875173888309565009205701481234460640064101| ≤ 10⁻⁵¹.
- **I(d)** (`isOrderNinePartsLimit_Id`, `coefficient_Id_iff`). The value `coefficientId` is an explicit integral. No decimal is proved.
- **III** (`isOrderNinePartsLimit_III`, `coefficient_III_iff`). The value `coefficientIII` is an explicit integral. No decimal is proved.
- **IV(a)** (`isOrderNineLimit_IVa`, `coefficient_IVa_iff`). The value `a1EightSetIVa` is an explicit integral. No decimal is proved.

**Not claimed.** The theorems say nothing about the existence of the complete four-loop coefficient. No statement of these groups is frozen.

## What the readers checked

- **Which diagrams.** The readers enumerated the diagrams with their own programs, without project data, and found the same numbers: 3, 15, 150 and
  18 diagrams, with 6, 38, 675 and 36 counterterm graphs. No diagram lies in two groups. The replaced counterterm parts of I(c) (6 graphs) and III (83 graphs) are the
  on-shell ones, and they exist and are unique.
- **Statement.** Quantifiers, order of the limits and normalization are those of the frozen group statements. The existence of the counterterms and of
  the limits is part of each conclusion.
- **Numbers.** I(c): the reader's own computation agrees in 23 digits; the other decimals rest on Lean's kernel and on the reader's replay of the
  exact tests. IV(a): the integral evaluates to 0.598842072031421…, not a proof. I(d): a numerical evaluation of the Lean
  definitions by the author of the proof gives 0.049514 ± 0.000012, and the reader's own program
  gives 0.04956 ± 0.00010 (estimated errors, no proof). III: the reader's own program gives
  1.41 ± 0.01 (two digits; part of it is extrapolated, and the error is the reader's estimate), while a control with a known value,
  0.90498, comes out as 0.907 ± 0.002. This excludes a wrong factor or a missing part above about 2%, nothing smaller.
- **Axioms.** Only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, no `native_decide`, no raised limit.

## Comparison with the literature

| Group | Here | Laporta (2017), [arXiv:1704.06996](https://arxiv.org/abs/1704.06996), Table 2 |
| --- | --- | --- |
| I(c) | 0.011130913987517388830956500920570148123446… (proved) | 0.011130913987517388830956500920570148123 |
| I(d) | exact formula only | 0.049513202559526235110472234651204851710 |
| III | exact formula only | 1.417687220711816721289649849474133935977 |
| IV(a) | exact formula only | 0.598842072031421820464649513201747727836 |

The published values are a comparison only. They are not used in any proof.

## Notes of the readers

1. **What group III means** is fixed by the definition `IsGroupIIIData`. It must be frozen together with the group theorem.
2. **Group V later.** A statement for group V must use the counterterm parts that remain after group III has taken its share.
3. **IV(d).** That every remaining light-by-light diagram lies in IV(d) was checked by enumeration outside Lean.
