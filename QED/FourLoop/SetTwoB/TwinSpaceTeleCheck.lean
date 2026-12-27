/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceTeleSystem
public import QED.FourLoop.SetTwoB.TwinSpaceTeleCertB
import Mathlib.Tactic.FinCases

/-!
# The forty relations hold coefficient by coefficient

For each form the derivative in the first square, minus the listed combination of the forms, minus
the derivative in the second square of the listed certificate is a combination of the sixteen
functions. All its coefficients vanish.
-/

@[expose] public section

namespace QED.ChainPilot.Twin.Space.Tele

/-- A function of `x` as a fraction in `x, y`. -/
def Coef.frac (c : Coef) : Frac :=
  ⟨[c.top.map fun a => [a]], c.den, [c.pows 0, c.pows 1, c.pows 2, c.pows 3, c.pows 4, c.pows 5]⟩

/-- Minus a combination of the forms. -/
def lessRow (l : List (Fin 40 × Coef)) : Comb :=
  l.map fun r => ((shape r.1).1, (r.2.frac.mul (powers₂ (shape r.1).2)).neg)

/-- Minus the derivative in the second square of a certificate. -/
def lessCert : List (Fin 16 × Fin 12 × Coef) → Comb
  | [] => []
  | r :: l => (r.1, (r.2.2.frac.mul (powersSecond r.2.1)).neg) ::
      (Comb.times (r.2.2.frac.mul (powers₂ r.2.1)).neg (second r.1) ++ lessCert l)

/-- The derivative of a form in the first square. -/
def firstForm (k : Fin 40) : Comb :=
  ((shape k).1, powersFirst (shape k).2) :: Comb.times (powers₂ (shape k).2) (first (shape k).1)

/-- The difference of the two sides of relation `k`. -/
def residual (k : Fin 40) : Comb := firstForm k ++ (lessRow (row k) ++ lessCert (certs k))

theorem residual0 : (residual 0).zero = true := by decide +kernel
theorem residual1 : (residual 1).zero = true := by decide +kernel
theorem residual2 : (residual 2).zero = true := by decide +kernel
theorem residual3 : (residual 3).zero = true := by decide +kernel
theorem residual4 : (residual 4).zero = true := by decide +kernel
theorem residual5 : (residual 5).zero = true := by decide +kernel
theorem residual6 : (residual 6).zero = true := by decide +kernel
theorem residual7 : (residual 7).zero = true := by decide +kernel
theorem residual8 : (residual 8).zero = true := by decide +kernel
theorem residual9 : (residual 9).zero = true := by decide +kernel
theorem residual10 : (residual 10).zero = true := by decide +kernel
theorem residual11 : (residual 11).zero = true := by decide +kernel
theorem residual12 : (residual 12).zero = true := by decide +kernel
theorem residual13 : (residual 13).zero = true := by decide +kernel
theorem residual14 : (residual 14).zero = true := by decide +kernel
theorem residual15 : (residual 15).zero = true := by decide +kernel
theorem residual16 : (residual 16).zero = true := by decide +kernel
theorem residual17 : (residual 17).zero = true := by decide +kernel
theorem residual18 : (residual 18).zero = true := by decide +kernel
theorem residual19 : (residual 19).zero = true := by decide +kernel
theorem residual20 : (residual 20).zero = true := by decide +kernel
theorem residual21 : (residual 21).zero = true := by decide +kernel
theorem residual22 : (residual 22).zero = true := by decide +kernel
theorem residual23 : (residual 23).zero = true := by decide +kernel
theorem residual24 : (residual 24).zero = true := by decide +kernel
theorem residual25 : (residual 25).zero = true := by decide +kernel
theorem residual26 : (residual 26).zero = true := by decide +kernel
theorem residual27 : (residual 27).zero = true := by decide +kernel
theorem residual28 : (residual 28).zero = true := by decide +kernel
theorem residual29 : (residual 29).zero = true := by decide +kernel
theorem residual30 : (residual 30).zero = true := by decide +kernel
theorem residual31 : (residual 31).zero = true := by decide +kernel
theorem residual32 : (residual 32).zero = true := by decide +kernel
theorem residual33 : (residual 33).zero = true := by decide +kernel
theorem residual34 : (residual 34).zero = true := by decide +kernel
theorem residual35 : (residual 35).zero = true := by decide +kernel
theorem residual36 : (residual 36).zero = true := by decide +kernel
theorem residual37 : (residual 37).zero = true := by decide +kernel
theorem residual38 : (residual 38).zero = true := by decide +kernel
theorem residual39 : (residual 39).zero = true := by decide +kernel

/-- All coefficients of the forty relations vanish. -/
theorem residual_zero (k : Fin 40) : (residual k).zero = true := by
  fin_cases k
  exacts [residual0, residual1, residual2, residual3, residual4, residual5, residual6,
    residual7, residual8, residual9, residual10, residual11, residual12, residual13, residual14,
    residual15, residual16, residual17, residual18, residual19, residual20, residual21,
    residual22, residual23, residual24, residual25, residual26, residual27, residual28,
    residual29, residual30, residual31, residual32, residual33, residual34, residual35,
    residual36, residual37, residual38, residual39]

end QED.ChainPilot.Twin.Space.Tele
end
