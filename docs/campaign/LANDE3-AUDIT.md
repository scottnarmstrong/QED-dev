# Statement audit of (G-L₅), (G-L₆), (G-L₇): the electron g through three loops from the LSZ amplitude

Date: 2026-12-28. Auditor: an independent AI agent that did not write the statements; read-only. Two rounds: the second one after the corrections. This is not a refereed review by people.
Declarations: `QED.Graded.IsVertexResponseMomentThrough` (definition), `QED.Graded.isLSZResponseMomentThrough_iff_vertex` and
`QED.Graded.landeFactor_through_three_loops` (theorems), decision D-91.

## Verdicts

- (G-L₅), definition: BODY_MATCH OK, PUBLIC_CARRIER OK, CHOICE_INDEPENDENCE OK for positive open-line mass; PASS.
- (G-L₆), equivalence: PASS. Premises: SOURCE 4, STANDING 0, TYPING 4, RULED 8, EXCESS 0.
- (G-L₇), g through three loops: PASS. Premises: SOURCE 6, STANDING 0, TYPING 10, RULED 12, EXCESS 0.
- Axioms of all three: `propext`, `Classical.choice`, `Quot.sound`. All hashes and definition closures in the manifest were computed again and agree.

## What was checked in Lean

- (G-L₅) is by definition the condition on the 1PI vertex with its counterterm graphs, with the spinors, the component and the factor 2 i m μ q of (G-L₃) and (R₀). At L = 0 it holds exactly for
  μ = e/(2m), so g = 2.
- For m > 0 there is exactly one admissible pair of momenta for every q.
- The premises are satisfiable: for every e ≠ 0, m > 0 and every L = 0, 1, 2, 3 there are regulators and counterterms renormalized through order e^(2L) with exactly one LSZ moment and exactly
  one vertex moment.
- The target of (G-L₇) is forced: if the statement holds for every η with another number in its place, that number is the stated target. The coefficients are forced when the statement holds for
  all charges, and so is the factor 4 of the moment when the target is not zero.
- Without e ≠ 0, (G-L₇) fails at e = 0; without m > 0 it fails at m = 0.
- At ε > 0 every connected graph of order at most 2b + 1 is integrable.

Outside Lean, numerically: `a1Four` = −0.328478965579…, `a1SixLR` = 1.181241456587….

## Findings and what was done

1. The first version of (G-L₆) had the premises e ≠ 0 and 2 ≤ b with L ≤ b. The auditor proved the statement without them. They were removed; the statement is now for every L ≤ 4 and
   counterterms renormalized through order e^(2L), and it implies the first version. The proof uses two lemmas of the auditor (`QED/GradedProof/Lande/LszVertexLeFour.lean`).
2. The docstring of (G-L₆) did not name the tadpoles, and it said that each insertion on an electron line vanishes; the sum does. Corrected.
3. The docstring of (G-L₅) used the label of the limit for the vertex. Corrected. The docstring of (G-L₇) now names e ≠ 0 and m > 0.
4. D-91 did not give the reason for renormalization through order e⁶, and did not say what is open at four loops. Added.

The interface hashes (`abi_sha256`) of (G-L₅) and (G-L₇) did not change by the corrections; the one of (G-L₆) changed with its statement.

Not changed: (G-L₆) assumes the complete renormalization (G₁₂). The auditor expects that the charge and photon conditions are not needed for the equivalence, but this is not proved.

## Not checked by the auditor

The texts of the sources, the proofs of (H₆) and of the two-loop inputs, and the proof modules line by line.
