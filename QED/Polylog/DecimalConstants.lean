/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.Polylog.DecimalInterval
public import QED.Polylog.DecimalZetaFive

/-! # Certified 108-decimal constant enclosures -/

@[expose] public section

open Real

namespace QED.Polylog

open DecimalInterval

/-- The rational 108-decimal interval for pi. -/
def piD108 : DecimalInterval := digits108
  3141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117067982148086

/-- The rational 108-decimal interval for logTwo. -/
def logTwoD108 : DecimalInterval := digits108
  693147180559945309417232121458176568075500134360255254120680009493393621969694715605863326996418687542001481

/-- The rational 108-decimal interval for liThree. -/
def liThreeD108 : DecimalInterval := digits108
  537213193608040200940623225594965826670402499340378170689761930718324080920138397330412359975439670048146974

/-- The rational 108-decimal interval for liFour. -/
def liFourD108 : DecimalInterval := digits108
  517479061673899386330758161898862945622377475141379258244319347977008281581864976936485777826560900647722864

/-- The interval for zeta three, four units wide in the 108th decimal place. -/
def zetaThreeD108 : DecimalInterval :=
  ⟨1202056903159594285399738161511449990764986292340498881792271555341838205786313090186455873609335258146199156 / 10 ^ 108,
    1202056903159594285399738161511449990764986292340498881792271555341838205786313090186455873609335258146199160 / 10 ^ 108⟩

/-- The rational 108-decimal interval for zetaFive. -/
def zetaFiveD108 : DecimalInterval := digits108
  1036927755143369926331365486457034168057080919501912811974192677903803589786281484560043106557133336379620341

/-- A finite arctangent interval computed at an inverse integer. -/
def atanDInterval (d n : ℕ) : DecimalInterval :=
  ⟨atanSum d (2 * n) / (decimalScale : ℚ),
    (atanSum d (2 * n + 1) + (2 * n + 1 : ℕ)) / (decimalScale : ℚ)⟩

/-- Machin's identity and the two alternating series bound pi. -/
theorem pi_contains_d108 : piD108.contains π := by
  have ha : (atanDInterval 5 41).contains (arctan (5 : ℝ)⁻¹) :=
    atan_interval 5 41 (by norm_num)
  have hb : (atanDInterval 239 12).contains (arctan (239 : ℝ)⁻¹) :=
    atan_interval 239 12 (by norm_num)
  have h := contains_sub (contains_scale ha 16 (by decide +kernel)) (contains_scale hb 4 (by decide +kernel))
  simp only [Rat.cast_ofNat] at h
  have e : 16 * arctan (5 : ℝ)⁻¹ - 4 * arctan (239 : ℝ)⁻¹ = π := by
    linarith [Real.four_mul_arctan_inv_5_sub_arctan_inv_239]
  rw [e] at h
  have hc : piD108.lo ≤ ((atanDInterval 5 41).scale 16 |>.sub
      ((atanDInterval 239 12).scale 4)).lo ∧
      ((atanDInterval 5 41).scale 16 |>.sub ((atanDInterval 239 12).scale 4)).hi ≤ piD108.hi := by
    decide +kernel
  exact contains_weaken h hc.1 hc.2

/-- The polylogarithm interval from the scaled finite sum and tail. -/
def halfDInterval (k n : ℕ) : DecimalInterval :=
  ⟨halfSum k n / (decimalScale : ℚ),
    (halfSum k n + (n : ℤ)) / (decimalScale : ℚ) + 1 / 2 ^ n⟩

/-- The logarithm of two is the first polylogarithm at one half. -/
theorem logTwo_contains_d108 : logTwoD108.contains (log 2) := by
  have h : (halfDInterval 1 380).contains (Li 1 (1 / 2)) := half_interval 1 380
  rw [Li_one_one_half] at h
  have hc : logTwoD108.lo ≤ (halfDInterval 1 380).lo ∧
      (halfDInterval 1 380).hi ≤ logTwoD108.hi := by decide +kernel
  exact contains_weaken h hc.1 hc.2

/-- The third polylogarithm at one half lies in the stated interval. -/
theorem liThree_contains_d108 : liThreeD108.contains (Li 3 (1 / 2)) := by
  have h : (halfDInterval 3 380).contains (Li 3 (1 / 2)) := half_interval 3 380
  have hc : liThreeD108.lo ≤ (halfDInterval 3 380).lo ∧
      (halfDInterval 3 380).hi ≤ liThreeD108.hi := by decide +kernel
  exact contains_weaken h hc.1 hc.2

/-- The fourth polylogarithm at one half lies in the stated interval. -/
theorem liFour_contains_d108 : liFourD108.contains (Li 4 (1 / 2)) := by
  have h : (halfDInterval 4 380).contains (Li 4 (1 / 2)) := half_interval 4 380
  have hc : liFourD108.lo ≤ (halfDInterval 4 380).lo ∧
      (halfDInterval 4 380).hi ≤ liFourD108.hi := by decide +kernel
  exact contains_weaken h hc.1 hc.2

/-- Landen's identity gives a high precision interval for zeta three. -/
theorem zetaThree_contains_d108 : zetaThreeD108.contains zeta3 := by
  have hp2 := contains_mul pi_contains_d108 pi_contains_d108 (by decide +kernel) (by decide +kernel)
  have hl2 := contains_mul logTwo_contains_d108 logTwo_contains_d108
    (by decide +kernel) (by decide +kernel)
  have hpl := contains_mul hp2 logTwo_contains_d108 (by decide +kernel) (by decide +kernel)
  have hl3 := contains_mul hl2 logTwo_contains_d108 (by decide +kernel) (by decide +kernel)
  have h := contains_scale (contains_sub (contains_add liThree_contains_d108
    (contains_scale hpl (1 / 12) (by decide +kernel))) (contains_scale hl3 (1 / 6) (by decide +kernel)))
    (8 / 7) (by decide +kernel)
  simp only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at h
  have e : (8 / 7 : ℝ) * (Li 3 (1 / 2) + 1 / 12 * (π * π * log 2) -
      1 / 6 * (log 2 * log 2 * log 2)) = zeta3 := by
    rw [zeta3_eq_Li_three_one_half]
    ring
  rw [e] at h
  exact contains_weaken h (by decide +kernel) (by decide +kernel)

/-- The interval produced by the Euler-accelerated alternating zeta series. -/
def fifthDInterval (n : ℕ) : DecimalInterval :=
  ⟨16 / 15 * ((fifthAcc n (n + 1)).2 / ((decimalScale : ℚ) * 2 ^ n)),
    16 / 15 * ((fifthAcc n (n + 1)).2 / ((decimalScale : ℚ) * 2 ^ n) +
      n / (decimalScale : ℚ) + 1 / 2 ^ n)⟩

/-- The Euler-accelerated series encloses zeta five. -/
theorem zetaFive_contains_d108 : zetaFiveD108.contains zeta5 := by
  have h : (fifthDInterval 380).contains zeta5 := fifth_interval 380
  have hc : zetaFiveD108.lo ≤ (fifthDInterval 380).lo ∧
      (fifthDInterval 380).hi ≤ zetaFiveD108.hi := by decide +kernel
  exact contains_weaken h hc.1 hc.2

end QED.Polylog
