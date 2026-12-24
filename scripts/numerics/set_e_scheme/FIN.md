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
