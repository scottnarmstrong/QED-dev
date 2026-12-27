/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetThree.Num.EndRows.Solution
public import QED.FourLoop.SetThree.Num.EndRows.AtInfinity.SolTests
public import QED.FourLoop.SetThree.Num.EndRows.AtZero.SolTests

/-!
# The conditions at the two ends with the approximate solutions

`atInfinity_conditions` and `atZero_conditions` for the approximate solutions `AtInfinity.sol` and
`AtZero.sol`. The rows give conditions for the distance of an admitted solution from the numbers
`solOnes / (3072 * 2 ^ 300)` at `T = 40` and at `T = 3 / 8`.

* At infinity there are `51` functions, the last one is the integral up to `T`. The condition for
  the limit contains the number of group III.
* At zero there are `50` functions. The condition for the limit contains the value of the vertex at
  `T = 0`.

There is no hypothesis on the approximate solutions; all their properties are tested by the kernel.
-/

@[expose] public section

open Finset
open QED.TwoLoop.VPUnit (rho)
open QED.Quadrature.ComplexPanel (stairVal)
open QED.Quadrature.EndRow (Sol)

namespace QED.FourLoop.SetThree.Num.EndRows

variable {Q : Reduction} {w : ℝ → Fin Q.J → ℝ} {F : ℝ → Fin Q.n → ℝ} {g : ℝ → ℝ}

/-- The approximate values at `T = 40`. -/
noncomputable def valInf (i : ℕ) : ℝ := (AtInfinity.solOnes.getD i 0 : ℝ) / (3072 * 2 ^ 300)

/-- The approximate values at `T = 3 / 8`. -/
noncomputable def valZero (i : ℕ) : ℝ := (AtZero.solOnes.getD i 0 : ℝ) / (3072 * 2 ^ 300)

theorem cast_den : ((3072 * 2 ^ 300 : ℕ) : ℝ) = 3072 * 2 ^ 300 := by
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]

theorem fn_inf_one (i : Fin AtInfinity.cert.n) :
    AtInfinity.sol.fn AtInfinity.cert 1 i = valInf i := by
  have h : AtInfinity.sol.Δ = 3072 * 2 ^ 300 := rfl
  rw [Sol.fn_one AtInfinity.sol_width, AtInfinity.sol_ones, valInf, h, cast_den]

theorem fn_zero_one (i : Fin AtZero.cert.n) :
    AtZero.sol.fn AtZero.cert 1 i = valZero i := by
  have h : AtZero.sol.Δ = 3072 * 2 ^ 300 := rfl
  rw [Sol.fn_one AtZero.sol_width, AtZero.sol_ones, valZero, h, cast_den]

/-- **The conditions at infinity.** For `k = 3` and `j = 0` the row gives the integral. -/
theorem atInfinity_conditions_sol (hQ : HasMatrix Q) (hs : ∀ T ∈ Q.sing, T < 40)
    (hF : Q.Admissible w F g) {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ i : Fin AtInfinity.cert.n, |allFun F g 40 i - valInf i| ≤ AtInfinity.cert.w i * M)
    {c : ℕ} (hc : c < 4) {j : ℕ} (hj : j < 6) :
    |∑ i : Fin AtInfinity.cert.n, (stairVal 1 (AtInfinity.cert.qs c j i) : ℝ) /
        (AtInfinity.cert.ch c).Δ * (allFun F g 40 i - valInf i) -
      if (AtInfinity.cert.ch c).k = 3 ∧ j = 0 then
        (∫ v in Set.Ioo (0 : ℝ) 1, rho v * g (4 / (1 - v ^ 2))) -
          AtInfinity.solLimit / (3072 * 2 ^ 300) else 0| ≤
      (M + 1 / 2 ^ 288) / 2 ^ 15 + 2 ^ 82 * (1 / 2 ^ 288) := by
  have h : AtInfinity.sol.Δ = 3072 * 2 ^ 300 := rfl
  have h2 := AtInfinity.solPassed.tendsto_fn
  rw [h, cast_den] at h2
  have key := atInfinity_conditions hQ hs hF (V := AtInfinity.sol.fn AtInfinity.cert)
    (r := AtInfinity.sol.res AtInfinity.cert) (M := M) (ρ := 1 / 2 ^ 288)
    (τ := AtInfinity.cert.h + AtInfinity.cert.kk + 3 / 2)
    (fun x hx i => Sol.hasDerivAt_fn AtInfinity.sol_width hx.1 i)
    (fun x hx i => AtInfinity.solPassed.abs_res_le AtInfinity.passed hx i)
    (fun i => by rw [fn_inf_one]; exact h1 i) hM (by positivity) h2
    (by have e1 : AtInfinity.cert.h = 3 := rfl
        have e2 : AtInfinity.cert.kk = 3 := rfl
        rw [e1, e2]; norm_num) hc hj
  simpa only [fn_inf_one] using key

/-- **The conditions at zero.** For `k = 3` and `j = 0` the row contains the value at `T = 0`. -/
theorem atZero_conditions_sol (hQ : HasMatrix Q) (hs : ∀ T ∈ Q.sing, 3 / 8 < T)
    (hF : Q.Admissible w F g) {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ i : Fin AtZero.cert.n, |allFun F g (3 / 8) i - valZero i| ≤ AtZero.cert.w i * M)
    {c : ℕ} (hc : c < 3) {j : ℕ} (hj : j < 4) :
    |∑ i : Fin AtZero.cert.n, (stairVal 1 (AtZero.cert.qs c j i) : ℝ) /
        (AtZero.cert.ch c).Δ * (allFun F g (3 / 8) i - valZero i) -
      if (AtZero.cert.ch c).k = 3 ∧ j = 0 then
        3 * QED.ThreeLoop.a1SixSetE - AtZero.solLimit / (3072 * 2 ^ 300) else 0| ≤
      (M + 1 / 2 ^ 289) / 2 ^ 20 + 2 ^ 68 * (1 / 2 ^ 289) := by
  have h : AtZero.sol.Δ = 3072 * 2 ^ 300 := rfl
  have h2 := AtZero.solPassed.tendsto_fn
  rw [h, cast_den] at h2
  have key := atZero_conditions hQ hs hF (V := AtZero.sol.fn AtZero.cert)
    (r := AtZero.sol.res AtZero.cert) (M := M) (ρ := 1 / 2 ^ 289)
    (τ := AtZero.cert.h + AtZero.cert.kk + 3 / 2)
    (fun x hx i => Sol.hasDerivAt_fn AtZero.sol_width hx.1 i)
    (fun x hx i => AtZero.solPassed.abs_res_le AtZero.passed hx i)
    (fun i => by rw [fn_zero_one]; exact h1 i) hM (by positivity) h2
    (by have e1 : AtZero.cert.h = 4 := rfl
        have e2 : AtZero.cert.kk = 3 := rfl
        rw [e1, e2]; norm_num) hc hj
  simpa only [fn_zero_one] using key

end QED.FourLoop.SetThree.Num.EndRows
end
