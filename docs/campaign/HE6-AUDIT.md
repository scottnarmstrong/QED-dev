# (HE₆) and (H₆): independent refute-first audit

Audit of 2026-12-24 by four independent agent readers who had no part in the proof, each with one part and the task to
refute the result. They reported separately, before the seal. It is not a refereed review by people.

Audited commit: `e2fc67b6` (branch `he6`). The sealed version differs from it, in Lean files, only by the two proof bodies and
two providers of the seal, and by comments (27 files; compared with the comments removed: identical).

| Part | Question | Verdict |
| --- | --- | --- |
| S | statement and definitions | PASS WITH NOTES, no blocker |
| T | axioms, rebuild from source, second checker | PASS WITH NOTES, no blocker |
| N | independent numbers | PASS WITH NOTES, no blocker |
| P | chain of the proof | PASS WITH NOTES, no blocker |

## Part S: statement and definitions

- The proved theorem and the frozen (HE₆) have equal types as elaborated expressions. Controls (another constant, another
  counterterm datum, another order) are rejected.
- Binders: none in excess of the source and the rulings. The statement reaches 169 definitions in 79 frozen modules, all sealed.
- Not vacuous: for e = m = 1 and every η the hypotheses can be met, with F₂ ≠ 0 for η ≤ 1/2 (proved in a scratch file, by means of
  the audited theorem).
- A separate program enumerates the contractions of order 7: 3 + 1 + 12 + 6 + 50 = 72 three-loop graphs in the sets (a) to (e), 28
  graphs that cancel by Furry's theorem, none left over. The 71 loop counterterm graphs of set (e) match the
  divergent subgraphs of its 50 diagrams one to one. Sets (c) and (e) share five counterterm graphs; (c) reads the vacuum-polarization
  share s and (e) reads D - s, so they count once.
- The sealed (HD₆) and the (HE₆) headline together give the frozen type of (H₆).
- Value: a1SixSetE = 0.904979269..., compatible with the published numerical value 0.90485(10) (S. Volkov, arXiv:1807.05281; read
  through a tool that summarises the page).
- Not checked in this part: the proof, any integration of diagrams. That the enumeration program matches the Lean definitions was checked by reading.

## Part P: chain of the proof

- The headline mentions only frozen definitions, so a wrong intermediate definition could mislead a reader but not make
  the headline true for a wrong reason.
- Stronger than needed, proved in scratch files: the regulated four-dimensional side and the d-dimensional side each tend to
  a1SixSetE; the common density is integrable and not zero almost everywhere; the integrand of I₁ is integrable.
- No hidden restriction on diagrams or parameters found; default values (integral of a non-integrable function, limits that do not
  exist) are excluded at the places tested.
- Notes: outdated comments, corrected before the seal. **Not claimed:** that the densities used at d ≠ 4 are the dimensionally
  regularized diagrams. (HE₆) does not assume it.
- Not checked in this part: the proofs of the nine relations of the scheme comparison, the generated tables and the changes of variables inside the
  steps for I₁ (kernel only); not every definition with a default value was traced.

## Part T: axioms, rebuild from source, second checker

- Rebuild: all 5865 modules in the import closure of the headlines of (HD₆) and (HE₆) and of the total were built from source with an empty
  artifact cache of the reader: exit status 0, no proof error. Two early runs overlapped and refused each other 16 file writes; the 240 modules
  written in that time were rebuilt alone, with byte-identical results. Mathlib was not rebuilt.
- Axioms: both headlines and the total depend only on `propext`, `Classical.choice` and `Quot.sound`. A traversal of all constants
  (186,037 for set (e), 218,730 for the total) found no `sorryAx`, no use of the draft anchors, no circularity, no `native_decide`, and nothing in the source that changes the
  meaning of a statement.
- Independent checker: nanoda 0.4.19, which does not use the Lean kernel, accepted all 157,309 theorems in the closure of (HE₆) and (H₆). The export
  was too large for one run and was checked in 27 slices; in a slice, the theorems of the other slices stand as axioms, and a separate program compared
  them with the export. Every theorem is in an accepted slice exactly once. A planted wrong proof was rejected.
- Replay by the Lean kernel (leanchecker): 5633 of the 5865 modules at the time of the verdict, none rejected. The 232 open modules are heavy ones, or were set aside when a run was
  stopped; the replay of these was still running. Of their 6956 theorems, nanoda has checked 6141; the other 815, in 45 modules, are outside the closure of the two
  statements and were checked by the build only. `QED/ChainProof/SetDDomRun.lean` did not finish in the normal mode and passed with its
  imports loaded at the exported level.
- Frozen files: guard passed, 279 of 279 hashes agree, `QED/Frozen` unchanged since the seal of (HD₆).
- Notes: 37 `run_cmd` blocks of set (e) generate definitions and theorems, which cannot be read as source text, so trust in them rests on the
  checkers. 1629 modules use `decide +kernel`.
- Not checked in this part: lean4lean (cannot read the files of this version). The result of the independent checker relies on the export tool and on the
  slicing and comparison programs of the reader.

## Part N: independent numbers

All programs of this part were written from the Lean definitions, without the numerical scripts of the project.

- Closed form: a1SixSetE equals the Laporta-Remiddi total (hep-ph/9602417, eq. (5), 1.181241456...) minus the sets (a) to (d), to 1e-74, and
  the published 0.904979 for this set (arXiv:1807.05281) in all printed digits.
- Master integrals: the 17 targets agree with the numbers printed by Laporta (hep-ph/0111123). From the Lean definitions:
  I₁ = -0.747235(35) against -0.747274; I₂ and I₄ within one standard deviation; I₃, I₆, I₇ at ε = 0.1 and 0.05 within 2.1; I₈, I₉, I₁₀ and I₁₂ to
  I₁₈ to 5e-8 or better; I₅ only to about 0.2 percent, the weakest of these checks.
- The common density of the scheme comparison: both sides agree to 6e-7 at two points with d = 4.37 and d = 4.61; the counterterm density agrees with a separate
  renormalization to 7e-12.
- Bare densities of all eight diagram classes against a separate calculation from the Feynman rules, at four points: at the point computed
  most precisely between 2e-12 and 2e-5, elsewhere up to 2e-3, limited by the quadrature of the reader.
- Three-loop total from the Feynman rules of the reader: 0.951 and 0.959, 0.924, 0.916 with 6, 8, 10 outer points; extrapolated 0.908 ± 0.01, with a rate of convergence taken
  from two loops. **This is a test at the level of one percent**: it excludes a missing class or a wrong sign, not a small error.
- Planted errors were seen where they were tried; none were planted for I₁₄, I₁₆, I₁₇, I₁₈ and for six of the eight classes.
- Note: the step from the momentum integrals to the closed or parametric forms of the masters is a recorded convention, not a theorem.
- Not checked in this part: the integral of the common density (kernel only), the reduction to masters except through the final value, the continuation of
  I₃, I₆, I₇ to ε = 0, the regulators and the order of the limits, any gauge other than Feynman gauge.

## Addendum of 2026-12-25: end of the replay by the Lean kernel

The replay that was open at the verdict has ended. Of the 5865 modules, 5862 passed in the normal mode, `QED/ChainProof/SetDDomRun.lean` among them. The other three
(`SetCMainBKKCov`, `SetDCovWordValue`, `SetDWardParamWordLimit` in `QED/ChainProof/`) need more than 40 GB of memory in the normal mode; they passed with
their imports loaded at the exported level, where a planted false proof was rejected. No module was rejected. The verdict is unchanged.
