# Four loops, group I(d) (15 diagrams), the decimals: audit and checks

Record of 2026-12-27. The statement, the data and the build were audited by one independent reader who had no part in the proofs. The reader was an AI
agent. This is not a refereed review by people.

## What is proved

The theorems are in [Decimals.lean](../../QED/FourLoop/SetOneD/Decimals.lean), namespace `QED.FourLoop.QuenchedLoop`. They have no hypotheses beyond "A
is a coefficient of the group".

- **Number** (`coefficientId_decimals`, `coefficient_Id_near`). Every coefficient A of (α/π)⁴ of group I(d), the one-loop vertex whose photon carries one
  electron loop with two photons inside it, together with its counterterms, satisfies

  |A − 0.049513202559526235110472234651204851710453970905483753987023| ≤ 2·10⁻⁶⁰.

- The hypothesis of `coefficient_Id_near` is word for word the left side of `coefficient_Id_iff`, the theorem that fixes the coefficient of the group. The
  number `coefficientId` is the one of that theorem; its definition was not changed.

**Not claimed.** The theorems say nothing about the other groups or about the existence of the complete four-loop coefficient. No statement of I(d) is
frozen.

## How the number is proved

The coefficient is one integral over a function of the squared momentum. The function is reduced, near dimension 4, to 38 master integrals. The masters satisfy a
system of linear differential equations, and nine coefficients at zero momentum fix the solution. The reductions are stored as certificates: identities between
polynomials that Lean's kernel multiplies out. The integral of the solution is then enclosed with approximate polynomial solutions, whose defects the
kernel bounds in exact integer arithmetic. Nothing is assumed about the stored numbers. The 528 new files are about 31 MB, nearly all of it data.

## What the reader checked

- **Statement.** One definition of the coefficient, no open hypothesis, both parts of the number explicit fractions. In exact arithmetic the final
  error is 1.39·10⁻⁶⁰, below the stated 2·10⁻⁶⁰.
- **Build from source.** All 528 new files were compiled again with Lean alone, without the build system and without its shared cache: no failure, no
  warning, 3.3 hours of processor time, at most 13 GB for one file. Examples: `Rel/CD43x11111112` 56 s and 4.2 GB, `WordCheck010212` 266 s and 4.4 GB,
  `WordCheck011022` 435 s and 13 GB. Of the unchanged files that they need, 122 checkers (in `QED/DimReg`, `QED/Quadrature` and `QED/Algebra`) were also
  compiled again; the other 6,923 were taken from an existing build of the same sources.
- **Axioms.** The new modules and the general modules beside them, 37,965 declarations with everything they use, need only `propext`, `Classical.choice` and
  `Quot.sound`. No declaration of the 7,573 loaded modules of the library contains `sorry` or is an axiom of its own. There is no `native_decide`
  and no raised limit in the new files.
- **Own value of the integral.** The reader solved the differential system with their own program, in ball arithmetic, without the stored approximate solutions. The
  system and the nine start coefficients were read from the Lean files. The result agrees with the stored fraction to about 7·10⁻⁷⁶. This is a
  high-precision computation, not a rigorous bound: the truncation error was not bounded.
- **Own values from the definition.** The renormalized function was integrated directly over the parameters at four momenta, without any reduction. It
  agrees with the Lean data within the errors, which are between 0.1 % and 1.5 %. Its first coefficient at zero momentum agrees with the
  three-loop slope of the literature in 20 digits.
- **Reduction.** The derivatives of all 36 masters with a differential equation agree with direct numerical integration at three points,
  within the errors; for some rows with large cancellations this is a weak test. The reduction and the start
  equations, two different sets of data, are consistent with each other in exact arithmetic modulo a large prime.
- **Smaller certificate.** For the word 012012 the multipliers are stored without their common factors (`GaussCert/Factor.lean`, `WordRelF.lean`).
  The reader read the soundness theorem: conclusion and hypotheses are those of the theorem used for the other words, except for the name and the data
  type of the check.

## Changed data

The reader changed single numbers in copies of the files and compiled the files that use them. Each change has a control run without a change, which
was accepted.

| | changes | rejected |
| --- | --- | --- |
| Before the last theorems were ready | 38 | 36 |
| With the finished proof | 37 | 35 |

Accepted in the first series:

1. A weight in the integration, increased by 1. A weight is only a bound, so the changed statement is still true. A weight divided by 1000 is rejected.
2. One coefficient of (d − 4)³ in the derivative of a master, −59072 → −59073. This is a wrong entry. The test used at that time looks only at low
   orders in d − 4. In the finished proof the same change is rejected, by the exact check `Red.slope_check29`, which `Red.certificates` uses.

Accepted in the second series: two changes of the fraction for the integral (`Infinity.value`), by 10⁻⁷⁵ and by 10⁻⁶¹. The theorem about this fraction
allows an error of 10⁻⁶⁰, so the changed statements are still true. Changes of the same fraction by 10⁻³⁸ and by 10⁻⁵⁹ are rejected.

The second series covers the derivatives of the masters, the reductions of all eight words, the sum of the words, the rows of the four sums, the start
equations and the explicit numbers. For the word 012012 it contains wrong multipliers and wrong common factors. In the last file, the two fractions must be
literally the ones proved before, so there even a change of the last digit is rejected.

## Comparison with the literature

| | Value |
| --- | --- |
| Proved here | 0.049513202559526235110472234651204851710453970905483753987023 ± 2·10⁻⁶⁰ |
| Laporta (2017), [arXiv:1704.06996](https://arxiv.org/abs/1704.06996), Table 2 | 0.049513202559526235110472234651204851710 |

The published value is a comparison only. The reader searched the new files for its digits: they occur only in the final statement.

## Changes to the repository

528 files are added, all under `QED/`. No existing Lean file is changed, and nothing in `QED/Frozen`. No new file has more than 1,500 lines.

**Not done.** No second proof checker was used. The full build of the library and the frozen-anchor guard were not run by the reader.
