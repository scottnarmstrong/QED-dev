# Four loops, group II(b) (6 diagrams): audit and checks

Record of 2026-12-26. The statement and the numerical data were audited by one independent agent reader who had no part in the proofs. This is
not a refereed review by people.

## What is proved

The theorems are in [TwinDecimals.lean](../../QED/FourLoop/SetTwoB/TwinDecimals.lean), namespace `QED.ChainPilot.Twin.Space`. They have no hypotheses
beyond "A is a coefficient of the group".

- **Existence** (`group_value`). The six diagrams of group II(b), a two-loop vertex with one electron loop on each of its two photons, together with
  their counterterms, have a coefficient of (α/π)⁴ when the regulators are removed, in the same order of limits as at three loops.
- **Number** (`group_value`, `coefficient_IIb_near`). Every coefficient A of the group satisfies

  |A − (−0.027675227696748088219826119099300416292261147)| ≤ 10⁻⁴⁴.

**Not claimed.** The theorems say nothing about the other groups or about the existence of the complete four-loop coefficient. No statement of
II(b) is frozen.

## How the number is proved

The coefficient is reduced to an integral of 54 functions of one variable that satisfy a system of linear differential equations. Approximate
polynomial solutions of the system are stored as integers. Lean's kernel checks with exact integer arithmetic how well they satisfy the equations, how
well neighbouring pieces fit together, and the two ends of the integral. Nothing is assumed about the stored numbers. The 681 files
are about 39 MB, nearly all of it data. One file needs about 14 GB of memory to build.

## What the reader checked

- **Statement.** The theorem speaks about the same diagrams and counterterm parts as the exact formula audited before; no hypothesis is left; the final
  inequality in exact arithmetic gives 5.93·10⁻⁴⁵.
- **Own value.** The reader computed the number again from the definitions with their own code:
  −0.02767522769674808821982611909930041629226114736834…, which differs from the proved number by 3.7·10⁻⁴⁶. This is a
  high-precision computation, not a rigorous bound.
- **Data.** The 54 start values, the integrand at three points, the differential system at two points, the residuals of the 14 pieces of the main path in
  exact arithmetic, both ends, and the tail of the logarithm series agree with the Lean files within the errors that Lean allows.
- **Axioms.** All 681 modules use only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no `native_decide` and no raised limit.

**Not replayed.** Seven pieces that lead to the start values, and the series at four ends, were checked through their output values only; their error bounds rest on
Lean's kernel. The kernel tests were not run a second time by the reader, and no second proof checker was used.

## Comparison with the literature

| | Value |
| --- | --- |
| Proved here | −0.027675227696748088219826119099300416292261147 ± 10⁻⁴⁴ |
| Laporta (2017), [arXiv:1704.06996](https://arxiv.org/abs/1704.06996), Table 2 | −0.027675227696748088219826119099300416292 |

The published value is a comparison only. It is not used in any proof.

## Build checks before the merge

Full build (12,456 jobs), frozen-anchor guard, one file that imports all new and all frozen modules, and no double names among 136,925 declarations. All 681 files are new;
no existing Lean file was changed.

## Open remarks (wording and form, none blocking)

1. Some file headers could say where their input is proved (`TwinSpaceSystem.lean`, `TwinEndFarValue.lean`, `TwinEndNearValue.lean`).
2. Four data files have more than 1,500 lines, and about 300 of 5,300 definitions have no description.
