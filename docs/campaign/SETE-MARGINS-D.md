# Set (e): completions and margins away from d = 4

Date: 2026-12-24, laptop session. Offline computation, **not Lean proofs**. Marks: [C] computed, [A] argued,
[O] open.

## 1. Completions

- The completions on branch `he6-completions` (f8a45ca) are confirmed **[C]**: a separate computation with d
  symbolic gives the same labels and coefficients for all ten families. A third, older code agrees at
  d = 5 and 6, at three random points for each family.
- In every family the labels outside the zero sectors equal the certificate target over Z[d].
- The earlier failed fits had too few trial labels. Those of f3i missed four labels whose coefficients
  vanish at d = 4.

## 2. Correction: the self-energy shape at generic d

The leading coefficient of a one-loop self-energy block is `M·f_d/2 + N·s_d(x)`, with x the electron share
of the block and `f_d = 2 + (d²−4)x/2` the on-shell mass row. The right non-mass shape is

    s_d(x) = (d+2)x − 4,        at d = 4 equal to 2(3x − 2).

`SETE-RESIDUAL.md` 9b.1 used 3x − 2 at every d. That changes M by O(d−4).

- **Derivation** (checked by hand by the orchestrator). The UV part of the one-loop vertex block gives
  `(d−2)²/2`. The kinetic part of the self-energy, `−(d−2)(1−x)`, becomes `−(d−2)(d+2)(1−x)/2` after the
  lift of the electron power from 1 to 2. Their Ward combination is
  `(d−2)²/2 − (d−2)(d+2)(1−x)/2 = (d−2)/2 · ((d+2)x − 4)`.
- **Test [C]** at d = 7, 9, 11: with this shape the one-soft faces factorize with constants that do not
  depend on d (section 3); with 3x − 2 the ratios depend on d. The orchestrator reran d = 7.
- **Margins do not detect this error.** They are 1 with either shape in f3h.
- **Consequence for the f3j pilot: the theorem stays usable [A].** `jSub_dominated` on `he6` (`SetEF3jDom.lean`)
  uses 3x − 2 at every d; its factor 2(d²+2) equals 6·f_d(2/3), which shows this. The theorem is true as
  stated. The old and new subtracted integrands agree at d = 4. If both have an integrable majorant near
  d = 4 (proved for the old one, supported by the margins for the new), the integral of their difference
  tends to 0 as d → 4. So the family's limit and the limit of its face terms are the same.
- **What the new shape buys.** The mass face cancels the mass counterterm exactly at every d, instead of up
  to a term that vanishes in the limit. With s_d the normalization is also simpler: for a leading part
  `u(c₀ + c₁x)`, `M = ((d+2)c₀ + 4c₁)/((d+2)(d−1))`, since f_d = 2(d−1) at x = 4/(d+2).
  **Use it for the face packets and for new families.** Whether to change f3j is a question of cost.
- **Scheme comparison.** Face identities at d ≠ 4 must state which shape they use. The constants of
  `SETE-RESIDUAL.md` 9b.2 were not recomputed; by the argument above their combined limit should not change
  [A]. The argument of 9c does not use this split.

## 3. One-soft faces at d != 4 [C at d = 7, 9, 11]

These were open in `SETE-RESIDUAL.md`. With the on-shell mass part subtracted and DR block integrals:

| face | value |
|---|---|
| f3h C₂ | −1/4 · F2₁(d) · (C₂ face of F1[f2b]) |
| f3b E, f3e E | −1/8 · F2₁(d) · (soft face of F1[f2a]), each |

This is the d = 4 pattern. No face fails.

## 4. Margins [C]

D-68 forests, undamped soft terms, real completions, new shape. Every term carries its own U and V powers at
the exact d; terms cancel only when their leading U agrees. **Every completed scan has minimum margin 1.**

| family | vectors at random d | ray entries scanned | also scanned |
|---|---|---|---|
| f3h | 45 | up to 8 (largest found 4) | d = 4, second random d |
| f3i | 382 | up to 3 | d = 4 (entries ≤ 2), second random d |
| f3b | 1394 | up to 3 | d = 4 (≤ 2), second random d (≤ 2) |
| f3g | 1071 | up to 3 | d = 4 (≤ 2), second random d (≤ 2) |
| f3c | 48 | up to 5, plus cone sampling (largest 4) | d = 4, second random d |
| f3a | 117 | up to 5, plus cone sampling (largest 7) | d = 4 (≤ 2) |
| f3d | 148 | up to 5, plus cone sampling (largest 7) | d = 4 (≤ 2) |
| f3f | 125 | up to 5 | |
| f3e | 571 | up to 2 | |
| f3j | 326 | up to 3 | |

- **Range of d.** At the scanned rays the margins stay positive for −1/3 < d − 4 < 2/3. For other rays, and
  uniformly in d, this is [A].
- **Controls at the same d.** The bare integrand, the subtraction with each forest element removed, and
  altered term coefficients all fail as they should, in all ten families. A wrong completion coefficient
  always gives new nonpositive bare rays (seven families tested).
- **Limit of the method.** The scans do not test the mass shape (section 2).

## 5. Open [O]

- Rays above the entry bounds; completeness of the ray lists of f3a, f3d, f3f.
- A direct recomputation of the constants of `SETE-RESIDUAL.md` 9b.2 with the new shape.
- Every majorant.

Scripts: untracked folder `.scratch/set_e_margins_d/` of the laptop checkout (`REPORT.md`, `D/`).
