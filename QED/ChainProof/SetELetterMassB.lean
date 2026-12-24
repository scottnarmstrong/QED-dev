/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ChainProof.SetELetterV1b
public import QED.ChainProof.SetELetF3hRb

/-!
# The mass row of f2b

`relMassB`: the mass insertions of f3j and f3h are the part f2b of the form factor with one mass
insertion. It holds for every ordered pair of photons, not only in the mean (`massB_eq`).
-/

@[expose] public section

open QED.DimReg.DilVal QED.ThreeLoopE QED.ThreeLoopE.Engine QED.ThreeLoopE.SetECert

namespace QED.ChainProof.SetECrossMaj

/-- The numerator of f3j in the letter `A` is the one of the certificate. -/
private theorem jMN_ok : CPoly.eqv SetEF3j.LetA.jMN V1b.jN = true := by decide +kernel

/-- **The mass row of f2b**, for every ordered pair of photons. -/
theorem massB_eq {d x y : ℝ} (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) :
    1 / 4 * closedRows.mj d x y + 1 / 6 * closedRows.mh d x y =
      ctTwoB 4 3 (f2bV1pTarget ++ ctF2bV1pRem) d x y := by
  have hj : massVal V1b.q SetEF3j.LetA.jMN d x y = massVal V1b.q V1b.jN d x y := by
    unfold massVal
    simp only [CPoly.eval_of_eqv jMN_ok]
  have hh : F3h.hM d x y = massVal V1b.q V1b.hN d x y := F3h.hM_eq_massVal hx hy
  have h := congrArg (fun t : ℝ => (t : ℂ)) (V1b.massVal_v1bN hd hx hy)
  rw [← hj, ← hh] at h
  push_cast [V1b.q] at h
  rw [ctTwoB_V1 d hx hy]
  simp only [closedRows, massC, F3h.cx₂, Complex.ofReal_re]
  linear_combination -(1 / 12) * h

/-- **The mass insertions of f3j and f3h are the part f2b of the form factor.** -/
theorem relMassB : RelMassB := fun d h4 _ x y hx hy => by
  exact congrArg₂ (· + ·) (massB_eq (by linarith) hx hy) (massB_eq (by linarith) hy hx)

end QED.ChainProof.SetECrossMaj
