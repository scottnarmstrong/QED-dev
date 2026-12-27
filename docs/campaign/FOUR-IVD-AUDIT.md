# Four loops, group IV(d) (18 diagrams): audit and checks of the exact formula

Record of 2026-12-27. The statement and the build were audited by two independent agent readers who had no part in the proofs. This is not a refereed review by people.

## What is proved

The theorems are in [InnerGroup.lean](../../QED/FourLoop/SetFour/InnerGroup.lean) and [InnerConverge.lean](../../QED/FourLoop/SetFour/InnerConverge.lean), namespace
`QED.FourLoop.InnerLight`. They have no hypotheses.

- **Existence** (`isOrderNineLimit_IVd`). The 18 diagrams with a light-by-light loop inside the open electron line and the external photon on that line have a
  coefficient of (α/π)⁴ when the regulators are removed, in the same order of limits as at three loops. The group needs no counterterm diagrams: the
  infinities of the single diagrams cancel in the sum over the six orders of the loop.
- **Formula and uniqueness** (`coefficient_IVd_iff`). The coefficient is `a1EightSetIVd`, and there is no other. `a1EightSetIVd` is −1/(256 π⁶) times an integral
  over three Euclidean four-momenta. The integrand is an explicit rational function of the momenta times the light-by-light tensor, which is itself
  an integral over Feynman parameters. The energies run along a shifted path that avoids the poles, and the integrand is averaged over four cyclic
  relabelings of the axes.
- **Convergence** (`integrable_a1EightSetIVd`). The integral converges absolutely.

**Not claimed.** No decimal is proved, so the 18 diagrams do not count in the progress meters. The theorems say nothing about the existence of the complete four-loop
coefficient. No statement of IV(d) is frozen.

## What the readers checked

- **Statement.** The final theorem has no hypothesis; every definition was followed down to `main`. The premises can be met together, and the coefficient exists and is
  unique, so the theorem is not empty. The integral is not 0 by convention: the outer integral and the inner one over the Feynman parameters both converge as theorems.
- **Which diagrams.** 18 diagrams and no counterterm diagrams. No diagram of IV(d) lies in another of the groups I to IV. In 12 of the 18, three neighbouring photons
  form a light-by-light vertex; the counterterm diagrams of that vertex have no closed loop and belong to group V.
- **Formula.** The reader derived the prefactor by hand and compared the integrand with the Feynman rules, written in their own program, at eight sets of momenta: the relative
  difference is at most 4·10⁻⁷ at six of them and at most 7.3·10⁻⁵ at the other two, where a coarser integration grid was used. This is floating-point evidence.
- **Build.** All 62 files were compiled from source, one by one, into an empty folder, for the audited version and again after the comments were corrected: no error, no
  warning. The 3,359 constants agree with those of the shared build in name, type and value. The axioms of all of them, read from the compiled files as data, are
  `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `native_decide` or raised limits; no notation, global instance or simp lemma that could change
  the meaning of the statement; nothing in `main` is changed. The script that writes the tables reproduces them byte for byte.
- **Kernel replay (additional).** Every proof passed Lean's kernel when its file was compiled. As an extra check the reader replays the
  compiled files in the kernel, each on its own: 23 of 62 passed, none was rejected. The run then stopped at its memory limit, so the other 39 files were not
  yet replayed at the merge.

**Not checked.** The readers read the definitions and statements, and the proofs only in places; the proofs rest on Lean's kernel. The value of the 12-dimensional integral was not computed by the readers.
The files of `main` below the 62 new ones were not compiled again. No second proof checker was used.

## Comparison with the literature

| | Value |
| --- | --- |
| Monte Carlo integration of the formula (not proved) | −0.9915 ± 0.0009; two later runs −0.9897 ± 0.0027 and −0.9875 ± 0.0026 |
| Laporta (2017), [arXiv:1704.06996](https://arxiv.org/abs/1704.06996), Table 2 | −0.990607260864552315… |

The errors of the Monte Carlo runs are statistical; the error of the grid used for the inner loop is not included. The published value is a comparison only. It is
not used in any proof.

## Build checks before the merge

Full build (15,952 jobs), frozen-anchor guard, one file that imports the new theorem and all frozen modules, and no double names among 211,550 declarations. All 62 Lean files are new; no
existing Lean file was changed. After the audit six comments were corrected; the code is unchanged.
