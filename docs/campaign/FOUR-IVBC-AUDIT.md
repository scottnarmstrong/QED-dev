# Four loops, groups IV(b) and IV(c) (108 diagrams): audit and checks of the exact formulas

Record of 2026-12-27. The two statements and the build were audited by three independent agent readers who had no part in the proofs of these groups. This is not a refereed
review by people.

## What is proved

The theorems are in [LoopGroupB.lean](../../QED/FourLoop/SetFour/LoopGroupB.lean) (IV(b), namespace `QED.FourLoop.LoopB`) and
[OpenGroup.lean](../../QED/FourLoop/SetFour/OpenGroup.lean) (IV(c), namespace `QED.FourLoop.OpenPhoton`). They have no hypotheses.

- **Existence** (`isOrderNineLimit_IVb`, `isOrderNineLimit_IVc`). Light-by-light diagrams with one more photon, inside the closed loop (IV(b), 60 diagrams) or on the open
  electron line (IV(c), 48 diagrams): together with their counterterm diagrams (48 and 30), each group has a coefficient of (α/π)⁴ when the regulators are removed, in the
  same order of limits as at three loops.
- **Formula and uniqueness** (`coefficient_IVb_iff`, `coefficient_IVc_iff`). The coefficients are `a1EightSetIVb` and `a1EightSetIVc`, and there are no others. Each is
  −1/(3072 π⁴) times an integral over two Euclidean four-momenta: three photon propagators, the electron line, and the light-by-light tensor. In IV(b) the tensor contains the
  inner photon and the mass counterterm, in IV(c) the electron line contains the additional photon with its mass and charge counterterms. The additional photon is written as an
  integral over its proper time `s`; no regulator is left in the formulas.
- **Convergence** (`integrable_integrandIVb`, `integrable_a1EightSetIVc`). The integrals converge absolutely.

**Not claimed.** No decimal is proved, so the 108 diagrams do not count in the progress meters. The theorems say nothing about the existence of the complete four-loop
coefficient. No statement of IV(b) or IV(c) is frozen.

## What the readers checked

- **Statements.** The final theorems have no hypothesis. `IsOrderNineLimit` is the frozen definition used for the finished groups; no existing file of `main` is changed. The premises
  can be met together and the coefficient is unique, so the theorems are not empty. None of the nested integrals is 0 by convention: each one converges as a theorem.
- **Which diagrams.** Both readers counted the diagrams themselves from the definition: 60 with 48 counterterm diagrams for IV(b), 48 with 30 for IV(c), none twice, none missing. For IV(b)
  it is proved in Lean that no diagram lies in another group; for IV(c) theorems separate it from most groups, and from I(c), I(d) and III it is separated by the labels of the diagram
  table, which gives each diagram one label. In 6 of the 48 diagrams of IV(c) the extra photon encloses the whole light-by-light vertex; the counterterm diagram of that vertex has no closed
  loop and belongs to group V.
- **Formula of IV(b).** The integrand agrees with the Feynman rules, written in the reader's own program, to about 5·10⁻¹⁵, for each of the six orders of the loop. The mass
  counterterm agrees with the reader's own formula in 10 digits. With the one-loop tensor in place of the two-loop tensor the same program gives 0.372 ± 0.010; the exact
  three-loop value is 0.3710. This is floating-point evidence.
- **Formula of IV(c).** Mass and charge counterterm agree with the reader's own calculation of the self-energy and the vertex on the mass shell in all printed digits, and the
  logarithms cancel with exactly these signs. With the plain electron line the reader's program gives 0.37122; the known three-loop value is 0.371005. This is floating-point evidence.
- **Build.** All 127 files were compiled from source, one by one, into an empty folder: no error, no warning. The files of IV(b) also compile without those of IV(c). The constants agree with
  those of the versions whose statements were audited, in type and value; the only difference is that four local abbreviations were written out. All new constants use only `propext`,
  `Classical.choice` and `Quot.sound`. No `sorry`, `native_decide` or raised limits; nothing in `main` is changed. The script that writes the tables reproduces them byte for byte.
- **Kernel replay (additional).** Every proof passed Lean's kernel when its file was compiled. As an extra check the reader replayed the compiled files in the same kernel, each
  on its own, after the merge: 127 of 127 files, 16,851 constants, none rejected. The other 5 of the 16,856 constants are helper definitions of the compiler, which no theorem uses and
  which the replay leaves out by design.

**Not checked.** The readers read the definitions and statements, and the proofs only in places; the proofs rest on Lean's kernel. No second proof checker was used.

## Comparison with the literature

| | IV(b) | IV(c) |
| --- | --- | --- |
| Reader's own program (Monte Carlo) | 0.806 ± 0.024 | −1.1416 ± 0.0027 |
| Quadrature of the formula (not by a reader) | 0.8227 ± 0.0006 (statistical; grid error at most about 0.0034) | −1.1383, error about 0.0006 |
| Reduction to master integrals, solved numerically (not by a reader) | 0.82228, stated error 0.0008 | |
| Laporta (2017), [arXiv:1704.06996](https://arxiv.org/abs/1704.06996), Table 2 | 0.822284485811… | −1.138822876459… |

These values were computed after the merge. They are floating-point evaluations of the formulas, not proofs, and their errors are estimates, not bounds. For each program the rules of the run were
fixed in writing before its first total. The published values were known to the authors of the programs; they are a comparison only and are not used in any proof. Earlier Monte Carlo values for IV(b)
were withdrawn because of a rounding error in the program.

## Build checks before the merge

Full build (16,079 jobs), frozen-anchor guard, one file that imports the new theorems and all frozen modules, and no double names among 213,677 declarations. All 127 Lean files are new; no
existing Lean file was changed. The generated tables of diagrams come from [graph_rows.py](../../scripts/numerics/four_loop/graph_rows.py).
