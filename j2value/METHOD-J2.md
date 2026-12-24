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
