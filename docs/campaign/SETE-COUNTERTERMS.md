# Set (e): the counterterm graphs and the survey coefficients (offline)

Date: 2026-12-24. Packet P10, part 1. Exact rational arithmetic, no Lean; the orchestrator reran the
comparison. The scripts are not in the repository.

## Result

The ten family certificates, summed with their multiplicities, reproduce the coefficients of the
survey combination (`setECombination`) for the masters I₁ to I₁₄ and I₁₇. The remaining difference, in
I₁₅, I₁₆ and I₁₈, equals the sum of the 71 counterterm graphs with **on-shell** counterterms in
dimension d. Checked at d = 17/5, 29/7, -13/3, 101/11, 577/13, 1009/3; no other monomial occurs. The
multipliers were derived from the graph classes and then compared; none was fitted.

## Multipliers

`T` is the tadpole, `μ_k = δm_k - δ₂_k` at levels k = 0, 1; `V1x`, `V2x` are the one- and two-loop pieces
(F1a; F2a + F2b) with x unit insertions on the electron line.

| classes | contribution |
| --- | --- |
| `seTwoG` (30) | 5 δ₁₀ V20 |
| `seTwoF` (24) | -4 δ₂₀ V20 + μ₀ V21 |
| `seOneGG` (3) | 3 δ₁₀² V10 |
| `seOneGF` (6) | -6 δ₁₀ δ₂₀ V10 + 3 δ₁₀ μ₀ V11 |
| `seOneFF` (3) | 3 δ₂₀² V10 - 3 δ₂₀ μ₀ V11 + μ₀² V12 |
| `repS2`, `repS3`, `repS4` | 3 δ₁₁ V10 |
| `repS0`, `repS1` | -2 δ₂₁ V10 + μ₁ V11 |

## Inputs and limits

- The Ward identity δ₁ = δ₂ is an input, not a result, of this check.
- The I₁₈ part of the families includes 1/6 of the numerator master of f3i (LR96's I₁₁).
- The check concerns the total in dimensional regularization with the on-shell counterterms. It
  says nothing about the photon-regulator scheme, about the leading-coefficient subtractions of
  `SETE-E6P0.md`, or about cancellation of the divergent residual between the two schemes
  (packet `sete-residual`).
