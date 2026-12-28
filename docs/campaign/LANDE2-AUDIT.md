# Statement audit of (G-L₃), (G-L₄): the electron g through two loops from the LSZ amplitude

Date: 2026-12-28. Auditor: an independent agent that did not write the statements; read-only.
Declarations: `QED.Graded.IsLSZResponseMomentThrough` (definition) and
`QED.Graded.landeFactor_through_two_loops` (theorem), decision D-88.

## Verdicts

- Definition: BODY_MATCH OK, PUBLIC_CARRIER OK, CHOICE_INDEPENDENCE OK for positive open-line mass; PASS with notes.
- Theorem: DECLARATION_FIDELITY PASS; SEALED; axioms `propext`, `Classical.choice`, `Quot.sound`; PASS with notes.
- Premises: SOURCE 6, STANDING 0, TYPING 17, RULED 18, EXCESS 0.

## What was checked in Lean

- For m > 0 the admissible momenta are exactly the Breit pairs, one for every q > 0; at L = 0 the moment is e/(2m) and g = 2.
- The premises are satisfiable: regulators exist for every m > 0 and every R_M, and the theorem then gives a moment.
- The target is forced: if the statement holds for every η with another number in its place, that number is the stated target.
- Eight wrong variants (coefficients, factor of the moment, mass ratio, number of loops, dropped premises) are rejected; the positive control passes.

## Notes and what was done

1. The docstring of (G-L₃) did not say that `m` is the open-line mass and is positive. Corrected.
2. "The amplitudes exist" holds for small q > 0. Corrected in the docstring.
3. D-88 item 6 named (L₆) in place of (L₇). Corrected.
4. The α² targets are not in (64.17) but in the sources cited at `a1Four`, `a2Four`. Corrected in the manifest's source range.

The corrections change prose only: the interface hashes (`abi_sha256`) of both declarations are the same before and after.

## Not checked by the auditor

The text of the primary source (its cache is not in the repository), the proof modules line by line, and the proof of (X₂).
