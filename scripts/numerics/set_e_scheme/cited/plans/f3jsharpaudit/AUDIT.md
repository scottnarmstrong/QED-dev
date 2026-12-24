# Audit of jSharp (f3j, sharp damping)

2026-12-24. Independent, refute-first. Object: `DEF.snapshot.md` (= DEF.md, sha b6a02b43…), `delta_table.snapshot.txt` (8e3e9f9b…), Lean commit 02295fe on `he6-f3jsharp`.
Offline exact arithmetic plus one small Lean evaluation file. No Lean file of the project was changed.

## Verdict: CONFIRMED
All twelve terms agree exactly between MYDEF.md, DEF.md and the Lean definition. The forest list is complete.

## Independence
- MYDEF.md is stamped 06:39:33. DEF.md first appeared at 06:40:43. MYDEF was written before I opened any file of the author.
- Leak, stated in MYDEF: a search in ROUTE.md showed me c = (d−2)²/(4(d−1)) and "e^{−Vx²}". Not used.
- Reused from my pilot audit: the closed form N, the soft terms, E[D3]. Checked again here (items 4, 6). I have no record of an earlier audit of E_f3j.
- The first version of DEF.md had Δ in units of the full trace and N in units of jpN. My comparison showed it (A, PA, AC differed); the author corrected it at the same time. All results below are for the corrected version. The wrong version is now a control.

## 1. Weight and lift of the insertion
- Own d-dimensional traces of f2b with the unit matrix on line 4 (d = 4..10; polynomial of degree 4 in d). Parent powers (1,1,3,3), no further lift of the outer lines.
- Exact identity in Q[d]: leading row of N along A = −f I − g_W G − (g_W−g_V) G_n; Δ = −I/(−(d−1)(d−2)) in jpN units. **Weight 1, block lift α5(−∂5).** Weight 2, wrong sign, wrong shape: detected.
- This also identifies the Q that DEF.md section 5 leaves open: Q = ((d−2)/2) G_n, G_n = f2b weighted by the number of insertions on line 4.
- The traces agree with f2bV0pTarget and −f2bV1pTarget label by label, up to declared zero sectors.
- `jsG` = the f2b trace: −(d−1)(d−2) jsG = my G, all 204 rows, in the lift (1,1,3,3). Factor 2 or a missing unit factor: detected.

## 2. Term by term, exact
- DEF text (own transcription) against MYDEF: 12/12 at d = 4 and d = 86/25, 5 points.
- Lean (literal transcription) against MYDEF: 12/12 at d = 4 and 42/11, 4 points.
- Controls: Δ × 2, Δ × 1001/1000, on-shell part × 1001/1000 and the old units change A, PA, AC. One table coefficient + 1 changes A, AC.

## 3. Units, by evaluating the Lean expressions
`LeanEval.lean`: theorem `term_cast` proves, for every S, rational d and rational α, that `jsTerm S d α` is the common factor times two exponentials with explicit rational coefficients (axioms: propext, Classical.choice, Quot.sound). `#eval` gives the coefficients.
At two points, d = 4 and d = 47/13, all twelve terms equal mine: both exponents, both coefficients of A, PA, AC, and U. So all terms are in the same units, those of the trace of f3jTarget.
The sign is (−1)^card with card printed by Lean.

## 4. The bare term at d ≠ 4
- Own three-loop trace = f3jTarget at d = 4, …, 10, two momentum points each (mod a 61-bit prime; the target has degree 5 in d).
- Closed form = Gaussian mean of the labels at d = 4 and 47/11, exact rationals. PASS.

## 5. Forest list
Absent from the 16 products {1,A,P,PA} × {1,C,D,DC}: PD, PAD, PDC, PADC. **Each is zero, exactly in d:**
- UV first: along D the critical weight is 2. [N]_3 starts at weight 5 and [Δ]_2 at weight 6. So T_D of the P and PA terms is 0, and C of it is 0.
- Other order: N_D and C(N_D) have degree 2 in (u,v), P needs 3. So also 0.
- d = 4 and 29/7: critical coefficients all 0; the control (N itself) is not 0.
- PC, PAC are in the list. Photon 1 soft with photon 0 hard is exponentially suppressed in the bare term; in the sum it converges (exponent −1, with A −2).

## 6. Soft terms on the parent numerator
- D: averaged over k3 only, before any integration over k1, k2, the order-2 part of the parent numerator is exactly −(d−1)(d−2)·16h·4·(D3D4)_lead (4 random points, two d). The form D3² − 4k1·k2, equal only after averaging, is rejected.
- C: the order-1 part in α is only z¹w⁰, completed by E[D3]/2. Here the hard k2, k3 are averaged at fixed α, so this holds pointwise in α, not pointwise in k2.
- DC = C applied to the exact D term. CD exact in items 2, 3.

## 7. Integral of jSharp − jSub, d = 4
Own direct evaluation: all terms summed in the integrand, no product form, scale integral exact, trapezoidal rule in five logistic variables.

| grid | two or three shifts, mean |
|---|---|
| 16⁵ | −177.305 ± 0.045 |
| 20⁵ | −176.918 ± 0.081 |
| 26⁵ (longer range) | −176.893 ± 0.072 |
| 36⁵ | −176.9363 ± 0.0007 |
| 44⁵ | **−176.9412 ± 0.0003** (shift spread only) |

Agrees with −176.941638589 to 5·10⁻⁴. Control: insertion weight 1.01 moves the value by −0.51 (same 26⁵ grid and shifts). The author's direct sum −174.4 ± 1.5 is a 1.7σ fluctuation or bias of that integrator, not a defect of the definition.

## 8. The constants taken from others
- 1/192 = 1/(48·∏Γ(ν)), ∏Γ(ν) = 4.
- g♯: own four-parameter integral of my G with sharp P and undamped C, /192: 7.99999998 (8). It does not enter the definition.

## Not covered
- That Δ and G are diagrams is not proved in Lean (offline only).
- Convergence was tested on a few scaling limits, not by a ray scan. No majorant was examined.
- Line regulators ∏α^{±η} are not part of the definition.
- Small: the comment in `plans/f3jsharp/defs.py` line 2 still says P = jpN; the code uses the full numerator.

Scripts: trace, fit2, interp, two, rowA, mydef, scal, lab, bare, cmp_def, cmp_lean, LeanEval + cmp_eval, gcheck, forest, soft, integ_own, gsharp (all in this folder).
