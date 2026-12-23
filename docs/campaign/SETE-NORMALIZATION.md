# Set (e) normalization: from the certificate target to F₂

Offline note of packet P6 (2026-12-23); numerical evidence, not a Lean result. The scripts named
below are not in the repository.


Answer. Let `X_L(d)` be the target combination of an L-loop open-line piece, evaluated on integrals in
the certificates' convention: denominators `k^2`, `(p-k)^2 - 1` (Kira, mostly-minus, m = 1), measure
`d^d k / (i pi^(d/2))` per loop. This is the convention of `QED.DimReg.OneLoopSchwinger.val`. Then

    F2 = (e^2/(16 pi^2))^L (4 pi)^(L(2-d/2)) * X_L(d) / (8 (d-1)(d-2)).

Hence `(4 pi^2/e^2)^L F2 = 4^(-L) (4 pi)^(L(2-d/2)) X_L(d) / (8 (d-1)(d-2))`, and for L = 3, the
normalization of `FixedLinkE` / (HE6):

    a = 64 pi^6 F2 / e^6 = + (4 pi)^(3(2-d/2)) * X_3(d) / (512 (d-1)(d-2)).

At d = 4 this is X_3/3072 (48 from the projector, 64 = 4^3 from the loops), sign PLUS for an open
line. The 512 agrees with the docstring of `SetEBridge.lean` and with `SetDCertFullMatch.lean`
(-512 there: the closed electron loop of set (d) gives the minus sign).

## Evidence

| step | check | script | result |
| --- | --- | --- | --- |
| projector, d = 4 | `seCovPauliValue V0 Ws` = F2 (e = 1, m = 1) for the jet of any vertex, i.e. `jetPauliValue` with the boost term | `jet_identity.py`, `peraxis.py`, `unit_id.py` | proved in Lean: `jetPauliValue_eq_axis`, `jetPauliValue_eq_seCovPauliValue` |
| targets are traces, L = 1, 2 | `f1aV0p`, `f2aV0p`, `f2bV0p` at d = 4 equal +48 x (trace sum in the convention of `seCovNumerator`), modulo labels in scaleless sectors (least-squares fit at random complex momenta) | `trace_low.py 2` | coefficient 1 to 1e-14, residual 1e-13 |
| same, L = 3 | ratio 1/48 for all ten families | trackb `trace_check.py` (inventory 2.4) | 1e-13; rerun here, all ten confirmed |
| L = 1, all d | the reduced `f1aV0p` over `32 (d-1)(d-2)` is `(4-d)(5-d)(d-2)/(8(d-3)) I(0,1)`, the closed form in `OneLoopBridge.pauliDRTadpole` | `norm_check.py` | identical rational function; limit 1/2 |
| L = 2 | `[f2aV0p + f2bV0p]/(128 (d-1)(d-2))` plus one-loop counterterms, d -> 4 | `two_loop.py` | -0.34416638743829646719, equal to the known quenched two-loop value 197/144 + zeta(2)/2 - 3 zeta(2) ln 2 + 3/4 zeta(3) - (119/36 - pi^2/3) to 20 digits; 1/eps^2 and 1/eps poles cancel |

The two-loop check used the equal-mass on-shell sunrise expansion through eps^2, recalled from the
literature (Fleischer-Kalmykov) and not looked up. The 20-digit agreement confirms it.

## What is not checked numerically

- The three-loop factor is NOT checked against a three-loop value. It follows from the per-loop factor
  being the same Feynman-rule constant `+e^2/(16 pi^2)` at each order (L = 1 and L = 2 confirm it) and
  from the d = 4 trace ratio 1/48 at L = 3.
- The bridge between the crossed two-loop graph of `TwoLoopBridgeTraceX/X` and `f2aV0p` graph by graph
  was not compared (that file says its overall constant is not fixed). Only the renormalized total was.
- No Lean theorem states the factor (it is part of L7).

## By-product: multipliers of the V1 pieces (second open question, up to two loops)

`f1aV1p` at d = 4 is MINUS the trace with a unit matrix inserted between two copies of a line
propagator (`trace_low.py`, coefficient -1). So with the bare mass `1 - dm`, the mass counterterm enters
as `- dm * V1p`, in the same normalization `4^(-L)/(8(d-1)(d-2))` at the loop order of the piece.
`two_loop.py` confirms it: with `-` the poles cancel and with `+` they do not. There
`dm = d2 = (e^2/(16 pi^2)) Gamma(eps) (3-2eps)/(1-2eps)` is the on-shell one-loop value in DR and the
wave-function counterterm multiplies the lower-order F2 by `-d2`.
The same sign -1 holds for `f2aV1p` and `f2bV1p` (`trace_v1.py`; logs `v1a.log`, `v1b.log`; residuals below
1e-12). `f1aV2p` was not checked.
