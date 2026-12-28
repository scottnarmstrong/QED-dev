# Statement audit of (G-L₈) to (G-L₁₁): the electron g through three loops with the muon and the tau

Date: 2026-12-28. Auditor: an independent AI agent that did not write the statements; read-only. Two rounds: the second one on the final texts. This is not a refereed review by people.
Declarations: `QED.Graded.IsLandeFactorThrough` (definition), `QED.Graded.exists_landeFactor_muon_tau`, `QED.Graded.exists_landeFactor_lepton` and
`QED.Graded.isLSZResponseMomentThrough_iff_vertex_lepton` (theorems), decision D-93.

## Verdicts

- (G-L₈), definition: BODY_MATCH OK, PUBLIC_CARRIER OK, CHOICE_INDEPENDENCE OK (at most one g, without a condition on the parameters); PASS.
- (G-L₉), g with the muon and the tau: PASS. Premises, with (G-L₈) expanded: SOURCE 4, STANDING 0, TYPING 18, RULED 21, EXCESS 0.
- (G-L₁₀), g with heavier leptons: PASS. Premises, with (G-L₈) expanded: SOURCE 5, STANDING 0, TYPING 16, RULED 17, EXCESS 0.
- (G-L₁₁), equivalence: PASS. Premises, with `hpos` expanded: SOURCE 3, STANDING 0, TYPING 6, RULED 10, EXCESS 0.
- Axioms of all four: `propext`, `Classical.choice`, `Quot.sound`.

## What was checked in Lean

- The body of (G-L₈) and the statements of (G-L₉) and (G-L₁₁) agree with transcriptions that the auditor wrote independently.
- (G-L₈) at L = 2 is by definition the statement of (G-L₄); without heavier leptons and at L = 3 it is equivalent to the one of (G-L₇). At L = 0 it gives g = 2. Only e and m of the parameters matter.
  Regulators exist for all masses and thresholds, so it is not vacuous.
- The first clause of (G-L₁₀) determines the function L on (0, 1). Without leptons (G-L₁₀) gives (G-L₇).
- A number A outside the interval of (G-L₉) is refuted, in particular the coefficient without the muon and the tau. (G-L₉) implies (HMμτ).
- (G-L₉) fails at e = 0, and so does the statement on g in (G-L₁₀); (G-L₁₀) fails at m = 0.
- (G-L₁₁) implies (G-L₆). Its premises can be met with heavier leptons for L ≤ 3, and with a lepton lighter than the external one at least for L = 0 and L = 1.

## Findings and what was done

1. In the first form of (G-L₉) the number A was chosen after the charge. The auditor proved the form with one A for all charges and masses with the given ratios, together with the clause that A is the
   sixth-order coefficient of the 1PI vertex. The author approved it in place of the first form.
2. The first form of (G-L₁₁) assumed that the electron is lighter than every other fermion, in six premises. The auditor proved it with the premise that all masses are positive. The author approved it
   in place of the first form. The final forms imply the first ones.
3. The project had no lemma for the uniqueness of g. Added: `QED/GradedProof/LeptonFamilies/Unique.lean`, with proofs of the auditor.
4. Docstrings: uniqueness needs no condition; no convergence of the series is asserted; the value of Passera (22) belongs to slightly different mass ratios; the photon counterterm is named; the existence
   of the counterterms in (G-L₁₁) is not asserted; (G-L₆) also assumes regulators heavier than the electron; the masses in (G-L₉) are positive. All corrected.

Not changed: (G-L₁₁) assumes the complete renormalization (G₁₂), although the proof does not use the charge condition or the mass-shell conditions of the other leptons. A common form of (G-L₇), (G-L₉) and
(G-L₁₀) exists: for e ≠ 0, m > 0 and heavier leptons, A is the coefficient of (Mu₆) if and only if g through three loops has the coefficient A. It is not frozen; one direction is
`QED.LeptonFamilies.landeFactor_of_limit`.

## Not checked by the auditor

The texts of Srednicki and of AKN, the proof modules line by line, the manifest and the hashes; for (G-L₁₁) with a lighter lepton, whether counterterms exist for L ≥ 3.
