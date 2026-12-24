# Proposal: amend D-67 (set (e), route K)

Drafted 2026-12-24 by the laptop session for Scott. **Accepted by Scott on 2026-12-24 and recorded as D-68
in `DECISIONS.md`**, which is the version in force; this file keeps the reasons and the risks. Evidence: `SETE-E6P0.md` and
`SETE-RESIDUAL.md`, both offline computations, not formal proofs.

## What the studies found

- Route K passes the margin gate at d = 4 for all ten families, after changes 1 to 3 below.
- Every tested face of the divergent residual cancels in both schemes, once the soft terms are changed.
- D-67.1 as written is not enough: its damped soft terms leave a scheme-dependent remainder, and its
  plain recipe fails for f3h.

## Proposed ruling

1. **Nested forests.** Use nested forest subtractions in every family except f3c (already a D-67.3
   fallback).
2. **Undamped soft terms.** Replace the closed-form damped soft terms of D-67.1 by lifts of plain labels,
   with the coefficients of `SETE-RESIDUAL.md` sections 7a and 8.
3. **On-shell mass.** Use the on-shell mass subtraction in all five one-loop self-energy blocks. f3h also
   needs the two-order soft terms of section 8.
4. **Close by the sum.** A family exports its domination and its face terms. Only the ten-family sum with
   the counterterm diagrams has a finite residual, on the dimensional-regularization side too.
5. **New packets.** Add the scheme comparison, preferably in the form of `SETE-RESIDUAL.md` section 9c
   (heavy-photon insertions, instead of two-loop constants block by block), and d-dependent scaleless
   completions for the nine families other than f3j.
6. **Pilot.** Release f3j for its domination theorem only, with the undamped terms. Its measured cost
   decides whether f3c follows as a second pilot. No other family starts before that.

## What could still go wrong

- No majorant has been built for any family; margins are ray checks, not integrability proofs.
- The scheme difference of the full three-loop sum is zero by a standard large-Λ argument
  (`SETE-RESIDUAL.md` section 9c), not by a proof. Its key identity, V = W for heavy-photon insertions
  at one and two loops, was checked numerically at three values of d. This affects the closing value,
  not any family's domination.
- The f3h C₂ and f3b E coefficients are computed at d = 4 only.
- Undamped margins away from d = 4 are checked for f3j only (with the on-shell mass of item 3: margin 1
  at d = 4 and at two random d).

## Alternative

Hold f3j until the argument of section 9c has a written proof. This is safer, but delays the cost
measurement on which the plan for the other nine families depends.
