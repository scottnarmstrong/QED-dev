# Audit: splitting lemma (IPRIME-SOFT §3), joint integrability, input list (GAP-v5 §6)

2026-12-24. Independent reader, refute first. No Lean, no commit; the Lean files were only read. Scripts and outputs: `plans/iprime/auditv5/`.
Marks: [P] by hand; [N] numerical. W1, W2 and (D4) are mine and are not audited here.

## Verdict

1. **Splitting lemma: holds.** I could not refute it. One step of the written proof is not proved where it stands (S1: "c_D is hard" is condition (K1), not a consequence of step 2). One restriction must be stated (S2: f3h).
2. **Lean definitions: all 36 soft terms split** as §3 says, with exponentials and, for f3j, with the true mass insertion `jsDel`.
3. **Joint integrability: holds,** with one line added (S3).
4. **Input list: no hole in the deduction, but the list is not complete.** Two used facts have no row (G2, G3), one row has a wrong "used" entry (G1), and one has a missing dependence (G4).

## 1. Own evaluator

`leandefs.py` is a transcription of the Lean text of `jSharp`, `bSharp`, `fgSharp` (terms 1, A, D, AD), `fhSharp`, `iSharp`. The tables are parsed from the Lean files; no writer's python is used. All arguments and exponents are exact rationals.

Comparison with values on record (`cmp.py`, `cmp.out`), d = 4:

| family | compared with | result |
|---|---|---|
| f3j | Lean `#eval` (`f3jsharpaudit/LeanEval.out`) | 24 of 24 exact |
| f3h | Lean `#eval` (`f3hdef/Eval.out`), one point | every part exact, up to the recorded sign |
| f3b | `f3bdef/leaneval.out`, one point | 14 of 14, to 4·10⁻¹⁵, absolute values |
| f3i, f3g | the writers' exact values, not a Lean evaluation | 24 of 24; 8 of 8 exact |

## 2. Rank tests on the Lean densities [N]

`rank.py`: 14 soft × 14 hard random rational points, 4000 bits, d = 4. The soft set is the letter's photon(s) plus any set of electrons; all such sets with 1 to 3 electrons (six lines) or 1 to 4 (seven lines) were tried.

| family | terms | soft parameters | rank |
|---|---|---|---|
| **f3j** | C, PC, AC, PAC, CD, ACD | a₀, α₃ | 1 |
| **f3j** | D, AD | a₀, a₁, α₃, α₄ | 1 |
| f3b | E, BE, AE, ABE, DE, ADE | a₁, α₅ | 1 |
| f3b | DE, ADE, second cut | a₀, α₃, α₄ | 1 |
| f3b | D, AD | a₀, a₁, α₃, α₄, α₅ | 1 |
| f3g | D, AD | a₀, a₁, α₃, α₄, α₆ | 1 |
| f3h | C, AC, BC, ABC | a₀, α₃ | 3 |
| f3h | DC, EC; ADC, BEC | a₀, α₃ | 2; 1 |
| f3h | D, AD; E, BE | a₀, a₁, α₃, α₄; a₀, a₂, α₃, α₅ | 1 |
| f3i | 1C, AC, BC, PC, PAC, PBC | a₀, α₃ | 1 |

- The pivot after the last kept one is below 10⁻¹²⁰³ relative to the first; kept pivots are above 10⁻⁵.
- **Controls:** every other set gives full rank 14, and the bare term has full rank for every set.
- So the gap named in SOFT §6 (f3j tested with other numerators, no exponentials) is closed.

**Is the hard factor the right one?** Rank does not see a wrong coefficient. `lead.py` scales the soft lines (a → s²a, α → sα, s = 2⁴⁰, 2⁴¹) and compares each soft term with the term it is subtracted from. In all 34 comparisons (f3h: also the sum over the UV letters) the order drops to −1, measure included, so the difference converges there. So at the tested point the coefficient in Lean is the true soft coefficient, also for AC, PAC in f3j with `jsDel`.

## 3. The proof of the lemma

| step | finding |
|---|---|
| 1, separation; H entire in κ | ✓. A line without hard photon keeps its factor. H is Gaussian at fixed parameters |
| 2, T_C | ✓. The rule p·k → (K−D)/2 and the transverse average have constant coefficients |
| 3, T_D | **S1** |
| 4, T_DC | ✓, given 3 |
| 5, row part | ✓ |

**S1 (step 3).** The definition (`H3-v4.md` §1) is c_D := lead_D(N)/lead_D(Λ_D), a quotient. Step 2 only shows that the leading part is a finite sum Σ_w c_w ⊗ (label w) with hard c_w. If two labels with different hard coefficients were present, the quotient would depend on the soft parameters. That there is one label is Lemma S together with the rows, that is **(K1)** of H3-v4.
*Repair:* "By (K1) the leading part has the one label Λ_D, so c_D is a combination of ∂_κ^βH(0)." The rank 1 found above for every D and E term supports (K1) at d = 4.

**S2 (f3h).** The lemma is stated for each single T_XT_S. For f3h, T_D(N) alone also contains the two-soft term X (SOFT §1). It cancels against T_D(T_BN), and the Lean terms D and AD are the differences D − BD and AD − ABD. State the lemma for these groups. Nothing changes later, since J_f contains only the groups.

## 4. Joint integrability (SOFT §2)

**The argument holds.** At fixed (α, a) the shifted contour gives the same Gaussian integral; the modulus is bounded line by line; Tonelli gives all parameters jointly. The label table and the Hölder step (4/5 + 1/5, uniform in w) are right. In every T_C label r ≤ ν − 2 − 2i, so (E2) applies.

**S3 (range of (E2)).** (E2) is stated for r < ν. Two places need more:
- a label with a zero power has r = ν on that line (D₂ in [2,0,2], [3,0,1]) if the line is in the parent;
- the lifted hard factors contain contracted lines, r ≥ ν.

*Repair [P]:*
- The same integral gives |D|^r(Re D)^{−ν} ≤ C(1+|K|²)^{r−ν} for every integer r ≥ 0. For r = ν this is a constant, as §2.3 assumes ("all other lines are bounded").
- For r > ν a line alone gives growth. So for h use the whole lifted numerator N_lift = I·∏_eD_e^{ν_e}, with I the trace integrand:

      ∫∏α_e^{ν_e−1}Γ(ν_e)⁻¹|N_lift e^{−Σα_eD_e}|dα = |I|·∏_e(|D_e|/Re D_e)^{ν_e} ≤ C|I|.

  Then Proposition A applies to I. This uses (N) as an identity of integrands, which is how row 5 states it. §2.4 says "take the whole numerator" but does not give this line.

**Ray test on the Lean terms [N]** (`rays.py`). SOFT tested parameters tending to 0 only. Sharp UV blocks have no damping in their electrons, so I also let electrons tend to infinity: photon weights 0..2, electron weights −2..2 (six lines) or −1..2 (seven lines), exponentials included. 3159 rays for each of f3h, f3j and 6784 for each of f3b, f3g, f3i, each soft term alone: **least margin 1** with the weight R. The rays are not a complete fan. Large photon parameters are cut by R and were not tested.

## 5. The input list of GAP-v5 (§6 against §§3–5)

| # | finding | action |
|---|---|---|
| **G1** | **Row 13 is used in D, not only in L.** §4 step 2 applies (D2) to products of UV constants and labels with two-loop reduced graphs, and (D2) needs (D1) for each factor. Step 3 uses F̂₁, F̂₂, h(x), Z₂ in DR through three loops. So (D) also rests on the lemma of row 13 | used: D, L |
| **G2** | **No row for the electron integrals at fixed a > 0, 3 < Re d < 5:** convergence, holomorphy in d, bounds by powers of max(a_i, 1/a_i), and the continuation of I_Q with real polar forms. The definition of DR, (D4) and W2 use it. Row 7 covers the UV letters only | new row, used D, L; status [P], PS §8 Step 0 and `DR1-v2.md` §§1, 3 |
| **G3** | **No row for the mirror identities** f3e = f3b and f3f = f3d with renamed photons. §2 replaces b_e by b_b; steps 2 and 3 of (M) and (D) then use the sum over all ten families | new row, used M, D; f3e: [P], PS §5. for f3f I found the statement (`H3-v4.md`, `ROUTE.md`) and numerical agreement (`FIN.md`), no written proof; the reflection argument should be the same. `SetEMirror.lean` is about the family vertex, not the densities |
| **G4** | Row 4 says "given 5–7". By S1 it also needs (K1) | "given 3, 5–8" |
| G5 | The equality "Lean density = J_f of H3-v4, with 1/∏Γ(ν_e) and P(d) as in §2" is used when an [L] result of row 15 enters (D) | name it in row 8 or 15 |

**Checked and found covered:** (D2) and (D3) are proved in §4 from (D1). The constants 48/3072 = 1/64 and setEConst(d)·P(d) = κ(d), and the formulas for j₂ and y₂, are right. The Lean filter l ≤ 𝓝[≠] 0 gives d ≠ 4 and eventually the disc. The mirror constraints on a, rm, rd, dr, fin match §2. (M) uses neither (FAM) nor a cut-off.

**Statuses overtaken by `plans/scheme/LOWER.md`** (read, not audited): it reports rows 6, 13, 19 and 20 for F, F′, j₁, j₂, y₂ as done, and adds a line to W1 and W2 for complex d. After that the weakest row is 15.

## 6. Not checked

- f3e has no Lean density of its own; it was not evaluated. Neither were the letters of f2a, f2b (a₂, j₂, y₂, S₂).
- `fgSharp`: the terms P, Q, PA, QA (they have no soft letter).
- All tests are at d = 4 and at random points; `lead.py` uses one point per family.
- The proofs behind the rows of §6, Lemma S and (K1) were taken as given.
