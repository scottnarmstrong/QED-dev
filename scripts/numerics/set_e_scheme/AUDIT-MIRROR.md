# Audit of `MIRROR.md` (f3e = f3b, f3f = f3d)

2026-12-24, independent reader, refute first. Offline; no Lean, no commit. Text as of 10:22.
Marks: [P] checked by hand; [X] exact modulo a 28-bit prime; [N] about 25 or more digits; [R] read.
Scripts and outputs: `plans/schemeB/auditE/mirror/`. All code is mine except where named.

## Verdict

**Yes: the Proposition holds, for every d, with the maps β_e, β_f as stated.** No error found. Nothing in the text must change; two remarks on scope are in §3.

## 1. Attacks

| attack | result |
|---|---|
| Lemma T at symbolic d | holds [P]: reversal keeps crossings of a pairing, and g^μ_μ = d on both sides |
| signs in the projector | hold [P]. Second term: θ gives −γ^α[γ_μ,γ_α]H·θL, and by the sum over α this is the other half. Third: θ(H[γ_μ,γ_α]H) = −H[γ_μ,γ_α]H, and before ↔ after changes σ_i. If the vertex splits segment i, its two halves change places too. **Each of the three terms was also tested alone** [X] |
| position j → 4 − j | [X] all 5 positions, both pairs, D = 4 (two points) and D = 6 (one), explicit γ matrices in D dimensions. Control j ↔ j agrees only at j = 2 |
| do the words and tables belong together? | [X] sum over j = Lean target + completion of the **same** family, for b, e, d, f, D = 4 and 6. The factor is 4 (= tr 1) in all four cases, so there is no hidden relative constant or sign. This matters because `f3eTarget`, `f3fTarget` are *defined* by relabelling |
| β_e, β_f, blocks, soft sets | [P] recomputed from the photon sets on each segment. All entries of the table in §1 are right |
| insertion with the unit matrix | [X] 4 of 4 positions reversed, D = 4 and 6, two points each; the same for G (block A removed), 3 of 3. Without reversal the unit-matrix case agrees nowhere |
| soft label | [P] f3e: segments {0}, {0,1}, {0}, {0,2}, {2}. With photon 1 hard the soft lines are 3 twice, 6, 5: label [2,1,1] for (k₁, k₃, k₁+k₃), the image of [1,2,1]. Agrees with `H3-v4.md` |
| c_D, photon names, nested letters, mass row, d ≠ 4 | [N] §2 |
| constants | [R] `bNu` = (1,1,1,2,2,3,2), ∏Γ = 2; `dNu` has ∏Γ = 1; `dFin` uses 1/3072 = `setEConst 4`; `bSharp` leaves out 1/2. Also [R]: `dSharp` has the forest 1, A, P, Q, PA, QA with the signs +, −, −, −, +, +, and its blocks are those of §1 |
| δ exponents, regulator, counterterm shares (§4) | [P] right: partner exponents (δ2, δ0, δ1) follow from β |

## 2. The gap named in the text, now tested [N, `par.py`]

"Not checked by machine: the soft letters and the complete mass row at d ≠ 4." I built all 14 terms of f3e from the lines and tables of f3e:
- own Gaussian mean of target + completion;
- every UV letter, c_D, c_E, and T_E(T_D N), as a limit in the scaled parameters of the **f3e** sets;
- Λ_D = E[D₃D₅D₆] and Λ_E = E[D₃] on the f3e lines.

Compared term by term with the writers' `bSharp` code (f3bdef) at β_e(α):

| d | α₁ | α₂ | terms equal |
|---|---|---|---|
| 4 | 0.0751694781742 | −0.272087722167 | 14 of 14, twice |
| 37/10 | 0.118219162706 | −0.443396944743 | 14 of 14, twice |
| 43/10 | 0.0218158501965 | 0.00508598344286 | 14 of 14, twice |

α₁ = (1/2, 2/3, 3, 5/4, 1/3, 2, 3/5), α₂ = (4/3, 1/5, 2/7, 3/2, 5/3, 1/2, 9/4). All 14 terms are nonzero at these points.
Two errors of my first program (loop momenta of decoupled blocks, scale factor 1/2 of T_E on the insertion) were found by this comparison and corrected; so it is sensitive to such factors.

## 3. Scope

1. In §2 the insertion Δ itself is f3b's table at β_e(α), not a table made for f3e. Its mirror property rests on the trace test of §1 (D = 4, 6) and on Lemma T.
2. `bSharp` was evaluated with the writers' Python code, which they compared with the Lean source; I did not evaluate Lean.
3. For f3f/f3d I tested the traces, not the six terms in the parameters. There Lemma T and the carried sets are the argument; `plans/mirror/dens_f.log` has the terms equal (not mine).
4. The caution in §4 of the text is needed: J_e = J_b∘β_e, not J_e = J_b at the same α.
