# Numerical test of c: the ten interior integrals

Packet `scheme`, 2026-12-24. Offline numerics, no Lean, no commit.

## 0. Prediction, written before any run

With the definitions of `ASSEMBLY.md` (sections 1 and 4, rule F0; ROUTE 6a, (D1)-(D6)), d = 4, λ = 0, Λ = ∞, fin f = (1/64)∫g_f:

    sharp damping, all ten families:      Σ fin f = a1SixSetE − c       = 0.904979269167 + 1.897759228844 = **2.802738498**
    pilot damping for f3c and f3j:        Σ fin f = a1SixSetE − c_pilot = 0.904979269167 + 4.146881252    = **5.051860522**
    f3c: fin(sharp) − fin(pilot) = E_f3c/64 = +0.515591079;   f3j: fin(sharp) − fin(pilot) = E_f3j/64 = −2.764713103
    two loops: Σ∫g (f2a, f2b, F₂, true insertion) = J₂* = 3.4933378, and J₂* − j₁*F* − a₂* = 0, that is a₂* − J₂* = −9

Target error 0.03. Any later change of a definition is recorded in section "Changes".

### Test rule, fixed 2026-12-24 06:20 CST, before any three-loop sum was formed (rule set by the coordinator)

- Required: total error σ of the ten-family sum ≤ 0.03. If this is not reached the result is **undecided**, not a pass.
- PASS if |sum − 2.802738| ≤ 2σ. FAIL if > 3σ. In between: double the statistics once with new seeds, then PASS if ≤ 2σ, FAIL otherwise.
- σ comes from independent random shifts. Cutoff and bias effects are estimated separately, by varying the cutoffs (largest spread of ln α, switch point to quadruple precision).
- f3c and f3j with both dampings: differences 0.515591 and −2.764713, same rule. Mirror pairs f3b/f3e and f3d/f3f are computed separately and must agree.
- Order: f2a and f2b to an error ≤ 0.01 each first. If f2b is more than 3σ from 2: stop.
- No definition is changed after a value has been seen without telling the coordinator first.
- **Disclosure.** When this rule was written I had already seen low-statistics test values (units a₃, 64·fin f) of seven families: f3c −119.6 ± 0.4 and −121.8 ± 1.6, f3a 45.1 ± 5.3 and 45.4 ± 4.7, f3d 79.9 ± 2.1 and 72.8 ± 1.1, f3f 80.0 ± 4.0, f3i 18.5 ± 6.5 and 17.7 ± 7.9, f3b 15.1 ± 2.3, f3e 28.2 ± 5.8.
  Test runs of f3g, f3h, f3j had been started; I had not read their values. No sum was formed. The definitions (tables T_*.txt, from tables.py) were written before all these runs and have not been changed since.

### Presentation of the soft letters, checked 2026-12-24 06:34 CST, before any three-loop sum was formed

Question (coordinator, after Astra's second audit, V2CHECKS.md section 4): are the soft letters in the tables T_*.txt the same presentation as L in j₂, that is, is their sum S₁J₂ + S₂F with exactly the S₂ = L + S₁² − T_C L used for c = −1.897759?

**Answer: yes, no shift is predicted.** Script work/fin/present_check.py (output present_check.out) reads every soft product from the generator of the tables; none is skipped. tables.py and the T files still have the recorded hashes. Coefficients are those in the subtracted density; common factor P₁ = 4y² − 4y with ∫P₁ = −F; overall sign (−1)³.

| kind | coefficient | from (family, segment of μ) | in j₂ |
|---|---|---|---|
| J₁₁₂, J₁₂₁, J₂₁₁ | −16 each | f3b 3, f3g 2, f3e 1 | f2a |
| J₂₂₀ | −16 | f3j 2 | f2b |
| J₃₁₀ and its on-shell row J₁₃J₁₁ | −32, +32 | f3h 1 and 3 (half each) | f2b |
| J₁₂² | +48 | f3b, f3e, f3j (16 each) | T_C L |
| J₁₂·∫δB, with ∫δB = −B′ | −32 | f3h 1 and 3 | T_C L |

- The first three rows are −L and the last two +T_C L, label by label and with exact denominators, as in work/asm/j2_const.py. No partial fractions and no elimination of k₁·k₂ occur. Deleting the hard photon gives the word of j₂: f3b, f3e, f3g → 0101 (f2a), f3h, f3j → 0110 (f2b).
- One-soft terms. f3i and f3j: −4J₁₂ times the UV-subtracted two-loop graphs 0101 and 0110, all three segments; this is S₁J₂ + S₁²F. f3h, f3b, f3e: the four terms add up to J₁₂P₁ times a one-loop factor whose integral is exactly 0 at d = 4 [sympy]. In d dimensions it is 0 by Z₁ = Z₂ on shell (used, not recomputed) and V₁ = W₁ = 2(d−2)/(dε) for the sharp letters [sympy]; the same V₁ is in j2_const.py.
- Total: S₁J₂ + S₁²F + (L − T_C L)F = S₁J₂ + S₂F, with S₂ of j2_const.py.
- Limits. This concerns the integrated letters. That each family converges with these letters is a separate input; the runs test it only by sampling. A first version of the script gave 8 instead of 0 for the one-soft factor, because it integrated the sharp exponent as V instead of the photon parameter V(1−x). The error was in the check, not in the tables.
- Disclosure: from the running production (2^20 × 8) I have by now seen f3c, f3a, f3d, f3f. No sum was formed.

### Which runs count, fixed 2026-12-24 06:37 CST, before any three-loop sum was formed

- The value for the rule is run M: all ten families, 2^21 points × 8 random shifts, seed 9001 (new). Run A (2^20 × 8, seed 4242, finished) is only an independent comparison. Read from run A so far: c, a, d, f, h.
- Pilot damping: f3c with the exponents of its two UV blocks replaced by F_P/U_P and nothing else changed (Tp_c.txt); f3j as the literal Lean density jSub at d = 4 (L_j.txt, from SetEF3jTable and SetEF3jDomPoly), independent of my letters. Its normalisation is tested by comparing the unsubtracted integrand, with every photon regulated, between L_j and T_j.
- Cutoffs: largest spread of ln α 45 → 35 → 60, switch to quadruple precision at spread 11 → 8, each at 2^20 × 8 with the seed of run A, so that the difference is mostly systematic.

## 1. Method

- **Densities.** Own evaluation from the Feynman graphs: for each family word and each of the 2n−1 segments s that carries μ, the Dirac trace is taken with explicit γ-matrices (work/fin/gen.py), giving polynomials in y_e, C_ef and the energy insertion Z_e. No label table, certificate or parent lift of the campaign enters. For three loops these are 50 vertex graphs. The projector is F₂ = A − F₁ as in ROUTE.
- **Letters.** UV: every vertex block (also a two-loop one, also around μ) with exponent e^{−Σ photon parameters}; one-loop self-energy blocks W(r̸ − 1)e^{−a} plus the on-shell mass row with e^{−Φ} and the true insertion (D1, D2); two-loop self-energy blocks with the sharp mass (D3); nested letters T_{PA} = T_A(T_P ·) (D4). Soft: C, D, E and nested ones by rule F0 with exact denominators, listed in section 0.
- **Natural against lifted densities.** The letters here sit on the natural Feynman representation, those of the campaign on lifted labels. The integrals of the letters are equal, not the integrands. That the forest sums then have the same integral is argued, not proved here; the two-loop test and the literal Lean density of f3j test it.
- **Integration.** Scale integral exact; projective integral over 4 (two loops) or 7 (three loops) logarithmic coordinates, with a rank-1 lattice and random shifts. The proposal uses the spread r of ln α, the pair (largest, smallest) and adaptive one-dimensional weights, mixed with 25% of a fixed broad proposal. The adaptation uses separate points, so it does not bias the estimate. All forest terms are summed pointwise before weighting; quadruple precision for r > 11 and wherever the sum of absolute terms exceeds 10⁹ times the result.

## 2. Two loops (fresh seeds, sharp damping, true insertion)

| graph | value | error | expected |
|---|---|---|---|
| f2a | 1.493550 | 0.000390 | 1.4933378 |
| f2b | 1.999956 | 0.000488 | 2 |
| a₂* − sum | −9.00017 | 0.00062 | −9 |

2^22 points × 16 shifts, seed 90210, 11 s and 16 s on 16 threads. An earlier pass (2^20 × 16) gave 1.4989 ± 0.0072 and 1.9960 ± 0.0064. The first version of the sampler had given 1.914 ± 0.042 for f2b; its adaptive weights had no broad component.

### Error estimate, rule fixed 2026-12-24 07:04 CST, before any three-loop sum was formed (question of the coordinator)

- *What the number means.* "Largest single weight" is the largest |contribution of one sample| to the value of **one shift** (|density·weight|/N, maximum over all shifts). Its share of the quoted mean is this divided by the number of shifts, that is by 8 in runs A and M. It is comparable to the quoted error there, so the worry is justified and σ needs support.
- *Second estimates.* (i) Plain Monte Carlo error rms/√(N·K), which ignores any gain from the lattice; meaningful only if the rms is stable in N, which is checked from 2^18 to 2^21. (ii) χ² over all ten families between independent passes: A (2^20 × 8, seed 4242), M (2^21 × 8, seed 9001) and an additional pass T (2^20 × 16, seed 5151, same tables). (iii) In pass T the mean without the 1, 4, 16, 32 largest samples. This is a diagnostic, not a corrected value: removal biases.
- *Rule.* σ₁ = shift error of M, multiplied by √(χ²/dof) if that exceeds 1. σ₂ = (i). The larger of the two is used, family by family, added in quadrature. Since a larger σ also makes PASS easier, the verdict with the plain shift error is reported beside it.
- The value for the rule stays run M alone. T is only for the error and for comparison.

### Miss of the f3c pilot check, and its cause (before any three-loop sum)

- **Miss.** The check written down in section 0 (Tp_c: my natural density with the exponents of the UV blocks replaced by F_P/U_P) gave fin(sharp) − fin(Tp_c) = 0.306527 ± 0.002264 instead of 0.515591. It stays recorded as a miss. Reported to the coordinator before anything was changed.
- **Cause, shown.** The Lean pilot puts e^{−F_P/U_P} on the block with electron powers 2, my run put it on the natural block with electron powers 1. F_P/U_P contains electron parameters, so the two letters have different integrals. kappa_nat.py (two-loop block, 48 nodes per direction, digits below stable from 36 to 48 nodes):

| block density | 4κ/64 | compare |
|---|---|---|
| natural (mine) | 0.3070669 | measured 0.306527 ± 0.002264 (0.2σ) |
| literal Lean table cGTable | 0.5155912 | E_f3c/64 = 0.515591079 |

  The digits of the first row were computed after the measured value was known. Nothing in them is fitted.
- **Sharp letter not affected.** e^{−a₁−a₂} contains photon parameters only. The electron integral of the block at fixed photons is the same for both densities: ratio 1.00000 at a₁ : a₂ = 1:1, 1:2.7, 1:0.1, 1:0.01.
- **Replacement.** The f3c pilot check is repeated with the literal Lean density cSub at d = 4 (gen_c.py, fin4.cpp: Wick recursion over the Lean labels, no numerator of mine).

### On-shell mass rows: natural against lifted form, 2026-12-24 07:41 CST, before any three-loop sum

Question (coordinator): does the mechanism of the f3c miss also affect the sharp tables, where e^{−Vx²} contains the electron parameter? **Answer: no.** My rows use electron power 1, but with the complete on-shell density n = 2 + (d−2)x, not a leading coefficient under a foreign exponential. Then the step to power 2 is exact:
−d/db [ n V^{−d/2} e^{−Vx²} ] = (u f_d + ρ_d) V^{−d/2} e^{−Vx²} for all d [sympy], x = b/V, V = a + b.

Numerical check (fixedph.py): three photon points, all electron parameters integrated. Lifted side: labels of the Lean targets with remainder, own Wick recursion; row c₀ + c₁x along A by a contour; (D1), (D2) with Ins = M/2 + G/3. Own side: tables.py. Normalisation 1/(48∏Γ(ν)), not fitted in the rows for b, e, g. Entries are the largest absolute difference over the three photon points.

| family, block | bare | Ins: Δ against M/2 + G/3 | whole letter T_A against (D2) | remark |
|---|---|---|---|---|
| f3j, A | 8e−8 | 3e−7 | 3e−7 | 36 nodes per direction |
| f3h, A and B | 2e−6 | 5e−7 | 2.5e−5 | 36 nodes |
| f3b, A | see text | 6e−5 | 7e−5 | 4-dimensional electron grid, 28 to 36 nodes |
| f3e, B | see text | 7e−5 | 1.4e−4 | the same |
| f3g, A | see text | 1.2e−5 | 4e−5 | the same |
| f3i | see text | – | – | no one-loop self-energy block, so no on-shell row; all UV letters have photon exponents only |

- With M/2 alone (c = 0) the insertion misses by 0.0014 to 0.55, so the check sees the coefficient.
- Bare for b, e, g, i on the coarser grids (14 and 20 nodes) agrees to about 1e−2 to 1e−4 and improves with the grid; this is quadrature, not a separate proof.
- Nested letters with an on-shell factor (f3h AB, f3j with C and D, f3b, f3e, f3g with P) were not compared one by one. The argument is the same: every other factor has either photon exponents only or its complete density. For f3j the packet f3jsharp compared all terms.
- Two bugs of this checker, found and fixed on the way: G counted the position of μ on the line of A twice; a closure used the matrices of the wrong block. Neither touches the tables or fin.cpp.

### Literal cSub: which run counts, 2026-12-24 07:56 CST

First run (2^17 × 8, seed 6006): pilot value −158.39 ± 2.67, difference to the sharp run M 0.577 ± 0.042 (1.5σ from 0.515591). Too weak; the lifted density has rarer and larger weights than mine. The run that counts is the second one (2^19 × 8, seed 7007), fixed here before its value is known. It is cut at ln(max α/min α) = 15. The part beyond 15 is not in the run: it is −0.66 in the first cSub run and −0.83 with my density Tp_c (units a₃). It is added as −0.75 ± 0.15, that is about 0.012 ± 0.002 in fin f. (A first version of this line gave 0.003, a misreading of the bin width; corrected before the value of the second run was known.)

### Result of the σ study, 2026-12-24 08:11 CST, before any three-loop sum

- χ² of the passes A, M, T over the ten families: 41.9 with the shift errors and 42.8 with the plain Monte Carlo errors, for 20 degrees of freedom. **Both are too small by a factor of about 1.45.** The largest single contributions are f3i (12.7) and f3c (8.6) with the shift errors.
- The rms is stable in N (2^20 to 2^21) within a few percent. Removing the 1 to 32 largest of 1.7·10⁷ samples moves the values by at most 0.37 (f3j), about one error. So no single point carries the result, but the tails are heavy enough to make 8 shifts optimistic.
- Consequence: the rule above gives σ = max(1.45 · shift error, MC error). Since the MC error fails the same test, I also give the stricter **σ_c = 1.46 · MC error** for every family and use σ_c, the larger one, for PASS/FAIL. Verdicts with the smaller errors are listed beside it.
- Mirror pairs in run M: f3b − f3e = −0.10 ± 0.23, f3d − f3f = −0.06 ± 0.08 (shift errors, units a₃): they agree.

### Where the excess of χ² comes from, and what follows, 2026-12-24 08:12 CST, before any three-loop sum

Contributions of the three passes (A, M, T), 2 degrees of freedom per family (excess.py):

| family | a | b | c | d | e | f | g | h | i | j | sum |
|---|---|---|---|---|---|---|---|---|---|---|---|
| with shift errors | 1.6 | 4.2 | **8.6** | 1.4 | 4.0 | 2.8 | 2.2 | 1.3 | **12.7** | 2.9 | 41.9 |
| with MC errors | 1.3 | 3.8 | **10.0** | 0.8 | **12.4** | 4.4 | 3.1 | 1.0 | 5.0 | 1.0 | 42.8 |

- **Not even.** f3c, f3e and f3i carry it. Without them χ² is 15.4 (MC) and 16.5 (shift) for 14 degrees of freedom.
- **No drift with N.** The largest run M lies between A and T for f3a, f3b, f3e, f3g and f3i. For f3c the outlier is T (low), for f3e it is A (low). A is below the mean in 7 of 10 families, which I read as chance or as rare large weights missing in the smallest pass.
- All families of a pass used the same random shifts, so their errors are correlated. In the total this cancels: the error from the shift totals is 0.0092 (M) and 0.0118 (T), against 0.0068 and 0.0116 in quadrature (corr.py; deviations from the means only).
- **Decision.** For f3c, f3e, f3i the value for the rule is replaced by a new run M2 with 2^22 × 16 points and new separate seeds (9103, 9105, 9109), four times the points of M or T, whatever it gives. Error for these three: 2 × MC error of M2, or its shift error if larger. The other seven keep run M with 1.46 × MC error, which overstates them. Runs A, M, T stay in the table for comparison.

### Which rule the soft letters follow, read from the code, 2026-12-24 08:23 CST, before any three-loop sum

**All families use the marked-word rule.** The letters are typed in work/fin/tables.py, function soft (line 84), as constant × P₁ × plain label with exact denominators. The two-soft label is built by soft2 (line 81) with numerator 1 (ONEP, line 78) on the electron lines of the marked word. Nothing is expanded or truncated by the program. The file has the hash recorded before all runs.

| family | lines | two-soft term |
|---|---|---|
| f3a, f3c, f3d, f3f | none | no soft letter (so f3c has none) |
| f3i | 88–90 | none; C is one-soft with numerator 1 |
| f3j | 88–90 (C), 91–92 (D, nested) | −16 P₁ · label (2,2) |
| f3h | 93–101 | −16 P₁ · label (3,1) with its on-shell row, twice |
| f3b, f3e | 102–110 | −16 P₁ · label (1,1,2) or (2,1,1) |
| f3g | 111 | −16 P₁ · label (1,2,1) |

- **No k₁·k₂ term can enter.** No two-soft product has a numerator, so there is no k₁·k₂ and no rewriting as D₁₂ − D₁ − D₂. k₁·k₂ occurs only inside the exact denominator D₁₂. The numerators that do occur (D·g in line 80, the row kh in line 96, F₁ and V in line 109) belong to one loop.
- **Limit.** The leading coefficients ±16 P₁, ±4 are entered by hand from ROUTE and ASSEMBLY, not extracted by this code. Support: the presentation check above, and for f3j the comparison of D and CD with the Lean definition at fixed photons (packet f3jsharp).

### Side checks, evaluated 2026-12-24 09:05 CST, before any three-loop sum

The work was interrupted at about 08:30 by an account error. All runs were complete afterwards: cutoffs 30 of 30 (8 shifts each), new runs for f3c, f3e, f3i 16 of 16 shifts, second cSub run 8 of 8. Hashes of the definitions unchanged.

- **f3c against the literal cSub: passes.** Pilot −154.106 ± 0.663 (2 × MC; shift error 0.536), with the part beyond 15 (−0.75 ± 0.15) −154.856. fin(sharp) − fin(pilot) = **0.5213 ± 0.0108**, expected 0.515591, 0.5σ (0.7σ with shift errors). The miss of Tp_c stays recorded above.
- **f3j against the literal jSub: passes.** −2.7643 ± 0.0077 (shift errors), expected −2.764713.
- **New runs.** f3c −121.490 (M −121.468, T −121.983), f3e 21.264 (M 21.185, A 19.934), f3i 17.732 (M 17.632, A 16.918), units a₃. They lie near run M; the earlier outliers were T for f3c and A for f3e and f3i. Their shift errors are 0.066, 0.077, 0.073.
- **Mirror pairs.** f3b − f3e = −0.18 ± 0.40, f3d − f3f = −0.06 ± 0.23.
- **Cutoffs.** Change of the total in fin f against run A: 35 instead of 45: +0.0006; 60 instead of 45: +0.0022; quadruple precision from 8 instead of 11: below 0.00001. The first two are not separable from noise. I take 0.002 as the estimate of the cutoff effect; it is not added to σ.

## 3. Result (sharp damping, formed 2026-12-24 09:06 CST by the rule above; `analyse.py sum`, `result.out`)

| family | fin f | error (rule) | shift error only | 64·fin f | run |
|---|---|---|---|---|---|
| f3a | +0.677522 | 0.004925 | 0.001797 | 43.3614 | M, 2^21 × 8 |
| f3b | +0.329472 | 0.005173 | 0.001940 | 21.0862 | M |
| f3c | −1.898288 | 0.001796 | 0.001034 | −121.4904 | new, 2^22 × 16 |
| f3d | +1.189131 | 0.002530 | 0.001073 | 76.1044 | M |
| f3e | +0.332242 | 0.003572 | 0.001198 | 21.2635 | new, 2^22 × 16 |
| f3f | +1.190061 | 0.002557 | 0.000731 | 76.1639 | M |
| f3g | +0.067783 | 0.003350 | 0.000860 | 4.3381 | M |
| f3h | +0.527000 | 0.005729 | 0.002196 | 33.7280 | M |
| f3i | +0.277055 | 0.004140 | 0.001133 | 17.7315 | new, 2^22 × 16 |
| f3j | +0.119221 | 0.008760 | 0.003706 | 7.6302 | M |
| **sum** | **+2.811200** | **0.014760** | 0.005636 | | |

    prediction 2.802738498;  difference +0.008462 = 0.57σ (1.50 with the plain shift errors);  σ = 0.0148 ≤ 0.03.   **PASS**

- For comparison, each earlier pass alone (error 1.46 × MC): A 2.7627 ± 0.0226, M 2.8088 ± 0.0160, T 2.8124 ± 0.0163. Run M alone, the choice before the χ² study, would also pass.
- *Pilot column, not an independent second test* (it shares eight families with the sharp sum): with the literal cSub and jSub the sum is 5.054 ± 0.019, prediction 5.051860522.
- *What this tests.* The value of c = −1.897759 at the level 0.015 (1σ), through a1SixSetE − Σ fin f, with densities that do not use the label tables of the campaign. An error of c below about 0.03 would not be seen.
- *What this does not test.* No majorant, no limit λ → 0 or Λ → ∞, nothing at d ≠ 4, not (TOT-D). The leading coefficients of the soft letters were entered by hand. Convergence of the ten integrals is only supported by the sampling.
- *Run times.* Run M 78 to 317 s per family on 16 threads; the new runs 690 to 1237 s; the literal cSub run 1122 s.

## 4. Changes

- **No definition was changed** after the prediction was written (`definitions.sha256`).
- Changed on the way, each recorded in section 0 before the sum: the f3c pilot check (Tp_c, a miss, replaced by the literal cSub); the errors (1.46 × MC, 2 × MC for f3c, f3e, f3i); the runs that count for f3c, f3e, f3i. The sampler was replaced before the final two-loop runs.
