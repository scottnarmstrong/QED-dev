# Independent value of j2 by direct integration

j2 = 45.0012141 +- 0.0000003 (f2a -24.9410827(3), f2b 69.942296743(4)); he6: 45.0012140699. Numerical, not a proof; the target was known beforehand. Rerun by the orchestrator on a coarser grid: 45.001198. Programs: branch set-e-study-scripts, folder j2value.

# Method for a direct value of j2 (written before any evaluation of j2)

2026-12-24. Target number known to me from the task text: 45.0012140699 (he6 session, dimensional reduction). It is not used below. Nothing is tuned to it.

## 1. Normalisation, from the definition

ASSEMBLY.md 3.2:  j2 = K12 - S1 j1 - S2,  K12 = F12 + h1 dF11 - V2 - V1 F11 + V1^2,  j1 = F11 - V1 - S1,  S1 = -4 J12,  S2 = L + S1^2 - T_C L.
The S1^2 terms cancel:   **j2 = K12 - S1 (F11 - V1) - L + T_C L.**

- F11, F12: my kind-t tables, measure prod da a^(nu-1)/Gamma(nu) U^(-2) exp(-F/U), loop measure 1/pi^(d/2). The tree value of the same trace (vertex gamma^mu, no loop) is
  4 [ sum_x tr(H gamma_mu H' gamma^mu) ] in the table's convention; it is computed in the code, not assumed, and must give 8. Then F = raw/8. No factor per loop: the vertex rule e^2/(16 pi^2) = x
  absorbs 1/(16 pi^2) and pi^(d/2). This is fixed by F2 at one loop = 2 (Schwinger, alpha/2pi in units x) and by j1 = 9/2, both checked first.
- F12 = (f2a + f2b)/8 with weight 1 each (f2b table already contains the three places of the external vertex; f2a likewise).
- h1 dF11 = -(on-shell mass) x (unit insertion): the row "on-shell density x insertion" of T_A in f2b. No separate term.
- -V1 F11: f2a A and B (vertex blocks) and f2b A (vertex on the inner line, and the non-mass part of the self-energy). -V2, +V1^2: P, PA, PB.
  That the A letters add up to -V1 F11 is the Ward identity V1 = W1 at the sharp point; it is not used numerically.
- S1 (F11 - V1): letters C, CA, E, EB (sum rule checked in j2_sum.py). L: D - DA and D. T_C L: DC - DAC, DC, DE.
So  j2 = [ I(f2a) + I(f2b) ] / 8,  I = integral over all Schwinger parameters of the signed sum of the 13 / 10 forests, d = 4, no regulator.

## 2. Integration

- Every term is c(alpha) exp(-E(alpha)), c a sum of homogeneous parts, E homogeneous of degree 1. The overall scale rho is integrated exactly:
  degree q >= 1 gives Gamma(q) c_q / E^q; degree 0 gives -c_0 ln E, and the sum of all c_0 must vanish at every point (checked).
- Left: 3 dimensions (f2b), 4 dimensions (f2a), in logarithms of ratios of parameters. The integrand is analytic there and falls off exponentially (all margins >= 1), so the
  trapezoidal rule on a lattice converges exponentially in 1/h. Step h, box size R.
- Densities: f2a from exact polynomials; f2b from the exact outer-loop polynomials of j2_letters.py (d = 4).

## 3. Error

- Vary h (at least three values), R (at least two), lattice origin, and the linear map of the logarithmic variables (at least two maps). Cancellation: double against long double or multiprecision at sample points and on a coarse lattice.
- Quoted error = largest spread among the finest runs, plus the change on enlarging R. Target 1e-4 relative; 1e-3 acceptable.

## 4. Validation, required first

one-loop F2 = 2, j1 = 9/2; two-loop F2 with the same integrator: I(f2a) + I(f2b) must equal a2 + 9 = 3.4933378 (a2 = -5.5066622, the known no-loop value). This uses residual -9.
The residual itself is a counterterm number (twoloop.py) and is not an integral of the present type.

## 5. Rule for agreement

Agreement: |mine - 45.0012140699| <= 3 x quoted error, with quoted error <= 0.045 (1e-3). Otherwise disagreement, to be traced on both sides; definitions stay fixed.

## 6. Not tested by this route

The mass row of D in f2b (DA and DAC are the same density, so they cancel identically); the regularised definitions (lambda, Lambda) or DR themselves; the letters are those of ASSEMBLY.md.

# Direct numerical value of j2 at d = 4, lambda = 0, Lambda = infinity

2026-12-24. Marks: [C] computed here, [A] taken from elsewhere, [O] open. Numerical evidence, not a proof.
Rules were fixed in METHOD-J2.md before any evaluation (14:24:50; first density generated later); that file has not been edited since.
The target 45.0012140699 was known to me from the task text. Nothing was fitted to it; no he6 script was used.

## Result [C]

| | raw integral I | I/8 |
|---|---|---|
| f2a, 13 forests | -199.528661(2) | **-24.9410827(3)** |
| f2b, 10 forests | 559.53837394(3) | **69.942296743(4)** |
| j2 | 360.009713(2) | **45.0012141(3)** |

Central value 45.0012140725; difference from 45.0012140699 (and from the closed form) 2.6e-9, far inside the quoted error 3e-7. By the METHOD rule: **agreement**.
The central values agree better than the error I can defend; do not quote 2.6e-9 as the accuracy.
The f2a/f2b split belongs to the letters of ASSEMBLY.md; I have no second source for the separate values [O].

## Normalisation

j2 = K12 - S1 j1 - S2 = K12 - S1(F11 - V1) - L + T_C L (S1^2 cancels) = [I(f2a) + I(f2b)]/8.
The 8 is the tree value of the same trace, computed: 8.0 [C]. h1 dF11 is the on-shell row of T_A in f2b.

## Method

Generator j2v_gen.py (exact rational polynomials, d = 4) -> dens_*.h, dens_*.pkl; integrator j2v.cpp.
f2a: new two-loop moment code from the kind-t label table. f2b: the d = 4 outer-loop polynomials of the published j2_letters.py (used read-only), new outer averages, P and PA added.
Overall scale integrated analytically; the rest (4 and 3 dimensions) by the trapezoidal rule in logarithms of parameter ratios.

## Validation [C]

| quantity | found | expected |
|---|---|---|
| one-loop F2 | 2.0000000000 | 2 |
| j1 | 4.5000000000 | 9/2 |
| two-loop F2 interior, f2b | 96.00000008/48 = 2.000000002 | 2 |
| two-loop F2 interior, f2a | 71.6802147/48 = 1.4933378 | 1.4933378 [A] |
| interior - 9 | -5.50666219 | -5.50666220, 16 x the known quenched two-loop coefficient [A] |

So the F2 residual is reproduced as a difference (known value minus integral = -9.00000000), not as an integral of its own.
Degree-0 coefficients sum to zero: at most 3e-122 relative with 120 digits at 40 points per density.

## Stability [C]

f2b (double-double): h = 0.7 ... 0.28, three linear maps, shifted origins, cutoffs to 1e-10. Finest runs 559.538373931 ... 559.538373957. Box 25: 559.5384052; box 35: 559.5383740.
f2a (double): finest runs with cutoff <= 1e-9: -199.528661305, -199.528661355, -199.528661358; sheared map at h = 0.45, 0.38: -199.528661354, -199.528659265. Box 25: -199.527653; box 32: -199.528634.
The sheared map converges more slowly in h: -199.5322 at 0.7, -199.528643 at 0.55.
f2a double against double-double, same lattice (h = 0.8): equal to 1e-12.
Generated C++ against 120-digit evaluation at 40 random points per density: double-double absolute error <= 1.1e-15.

One problem met: f2b in plain double precision failed (nan). At a0 >> all others the pieces 1/A and D/DA grow (5e5 at ratios 1e-9 to 1e-14, 5e16 further out) and cancel; rounding noise led the lattice outward.
The exact sum decays there (250 digits: -9.4e-9, -1.1e-23, -1.1e-53 along one ray). All f2b values of the final integral are double-double.

## What this tests

- The value of the full forest sum with the letters of ASSEMBLY.md, sharp damping, on-shell true insertion in A, nested T_C applied to the whole D letter, and the normalisation of the j2 combination.
- Agreement of a four-dimensional subtracted integral with the dimensional-reduction value, which uses no subtraction in the integrand.

## What it does not test [O]

- The mass row of D in f2b: DA and DAC are the same density and cancel identically, so any coefficient there gives the same j2.
- The definitions with lambda and Lambda and the exchange of those limits with the integral.
- The definitions themselves: ASSEMBLY.md section 3.2 was the input for the letters and the combination.
- The closed form: agreement to 3e-7 supports the number, it does not prove the formula.
- Shared input inside my own work: the label tables (objs.py) and the f2b letters (j2_letters.py) are those of my earlier margin scans. The F2 check exercises the same code for forests 1 and A/B and the f2b soft letter; the kind-t letters P, PA, PB and D, DC, DE have no separate value check, only the total.
- No rigorous error bound; the error is the observed spread.

## Files

METHOD-J2.md, j2v_gen.py, dens_{2ap,2bp,2at,2bt}.{h,pkl}, j2v.cpp, dd.h, j2v_build.sh, j2v_one.py, j2v_mp.py, j2v_pt.py, run2a.sh, run2a_b.sh; logs val_2ap.txt, val_2bp.txt, val_2bt.txt, val_2at.txt, val_2a_full.txt, val_2a_fine.txt.
