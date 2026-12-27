/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.CentreNumbers
public import QED.FourLoop.SetThree.Num.CentreLow1
public import QED.FourLoop.SetThree.Num.CentreLow2
public import QED.FourLoop.SetThree.Num.CentreLow3
public import QED.FourLoop.SetThree.Num.CentreLow4
public import QED.FourLoop.SetThree.Num.Disc.D4.Pass1
public import QED.FourLoop.SetThree.Num.Disc.D4.Pass2
public import QED.FourLoop.SetThree.Num.Disc.D4.Pass3
public import QED.FourLoop.SetThree.Num.Disc.D4.Pass4
public import QED.FourLoop.SetThree.Num.Disc.D4.Pass5
public import QED.FourLoop.SetThree.Num.Disc.D4.Pass6
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The start of both paths at `T = 4`

`near_four`: a multiple of an admitted solution is close to a sum of the `26` columns of `disc4` at
the points `z = 1 / 4` and `z = - 1 / 4`, where `T = 4 + 7 z / 4`. The error is at most one unit for
each column, times its coefficient and the weight. The coefficient of the last column can be
prescribed.
-/

@[expose] public section

open QED.Quadrature QED.Quadrature.ComplexPanel

namespace QED.FourLoop.SetThree.Num.Final

/-- The errors at the start: one unit for each column. -/
def startUnit : List ℕ := List.replicate 26 1

/-- The tests of the values at `T = 4`. -/
theorem start_mat : StartTest (fun c => (centre []).col (disc4.getD c .zero)) headPrime headMat
    headInv where
  value := by decide +kernel
  inverse := head_inverse
  zero := by decide +kernel
  vertex := by decide +kernel

/-- All columns have all tests on the disc around `T = 4`. -/
theorem centred4 : ∀ c < 26, Centred 6 (disc4.getD c .zero) := by
  intro c hc
  interval_cases c
  · exact centred_of_passed passed4c0 low4c0
  · exact centred_of_passed passed4c1 low4c1
  · exact centred_of_passed passed4c2 low4c2
  · exact centred_of_passed passed4c3 low4c3
  · exact centred_of_passed passed4c4 low4c4
  · exact centred_of_passed passed4c5 low4c5
  · exact centred_of_passed passed4c6 low4c6
  · exact centred_of_passed passed4c7 low4c7
  · exact centred_of_passed passed4c8 low4c8
  · exact centred_of_passed passed4c9 low4c9
  · exact centred_of_passed passed4c10 low4c10
  · exact centred_of_passed passed4c11 low4c11
  · exact centred_of_passed passed4c12 low4c12
  · exact centred_of_passed passed4c13 low4c13
  · exact centred_of_passed passed4c14 low4c14
  · exact centred_of_passed passed4c15 low4c15
  · exact centred_of_passed passed4c16 low4c16
  · exact centred_of_passed passed4c17 low4c17
  · exact centred_of_passed passed4c18 low4c18
  · exact centred_of_passed passed4c19 low4c19
  · exact centred_of_passed passed4c20 low4c20
  · exact centred_of_passed passed4c21 low4c21
  · exact centred_of_passed passed4c22 low4c22
  · exact centred_of_passed passed4c23 low4c23
  · exact centred_of_passed passed4c24 low4c24
  · exact centred_of_passed passed4c25 low4c25

theorem start_rest : ∀ c < 26, ∀ i < 51, resStart 4 startWt (startUnit.getD c 0)
    ((disc4.getD c .zero).E.getD i 0) i = true := by
  decide +kernel

/-- **The start of both paths** for the multiple `t W` of an admitted solution. -/
theorem near_four {S : SysData} (hS : IsFinal S) {F : ℝ → Fin S.n → ℝ} {g : ℝ → ℝ}
    {W : ℕ → ℂ → ℂ} (hW : Continued S F g W) {t : ℝ} (ht : t ≠ 0) (r : ℝ) :
    ∃ x : ℕ → ℝ, x 25 = r ∧
      NearCols (centre wtUp) 51 disc4 (fun i T => t * W i T) x (pnt ⟨1, 0⟩ 4) startUnit ∧
      NearCols (centre wtDown) 50 disc4 (fun i T => t * W i T) x (pnt ⟨-1, 0⟩ 4) startUnit := by
  obtain ⟨x, h1, h2⟩ :=
    exists_coefficients hS hW (by norm_num) centred4 headPrime_prime start_mat (r / t)
  have key {v : List ℕ} {N Λ : ℕ} {σ : ℤ} (hσ : σ.natAbs = 1) (hN : N ≤ 51)
      (hv : weightTest 4 Λ N startWt v = true)
      (hE : startErr 6 4 1000 startK Λ startUnit startUnit = true) :=
    near_smul (near_start hS hW (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) rfl
      centred4 start_grow start_rest h2 hσ hN hv hE) t
  exact ⟨fun c => t * x c, (congrArg (t * ·) h1).trans (mul_div_cancel₀ _ ht),
    key (Λ := startUp) rfl (by norm_num) (by decide +kernel) (by decide +kernel),
    key (Λ := startDown) rfl (by norm_num) (by decide +kernel) (by decide +kernel)⟩

end QED.FourLoop.SetThree.Num.Final
end
