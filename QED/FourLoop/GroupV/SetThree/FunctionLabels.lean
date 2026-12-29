/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.GroupV.EndFunctions
public import QED.FourLoop.GroupV.EndExt
public import QED.FourLoop.GroupV.Path.Base
public import QED.FourLoop.GroupV.Relations.TargetLimit
public import QED.FourLoop.SetThree.Num.AssemblyPairs

/-!
# The numbered functions as combinations of the integrals of the hosts

Each of the 434 functions is an integral of a host, or half a sum of such integrals with powers of
`z`.
-/

open Finset Filter Topology QED.DimReg QED.DimReg.GaussCert
open QED.DimReg.TwoLoopSESector (Irr)
open QED.Algebra.CompactCert (dgt)
open QED.Algebra.RowCert (Side Poly)
open QED.FourLoop.SetThree.Num (toFour toFour_nhds toFour_irr_real)

@[expose] public section

namespace QED.FourLoop.GroupV.SetThree

/-- The label of the function `j` belongs to a host. -/
def isHostFunction (j : ℕ) : Bool := Nat.blt (fnKey j / 16 ^ 14) 17

/-- The row of `endRows` for a function with a numerator. -/
def numeratorRow (j : ℕ) : ℕ × ℕ × List (ℕ × ℕ × ℤ) :=
  (endRows.find? fun r => Nat.beq r.2.1 (fnKey j)).getD (0, 0, [])

/-- The function `j` times `dnOf j` as labels of the hosts: label, power of `z`, coefficient. -/
def hostTerms (j : ℕ) : List (ℕ × ℕ × ℤ) :=
    bif isHostFunction j then [(fnKey j, 0, 1)] else (numeratorRow j).2.2

/-- The denominator of the function `j` in terms of the integrals of the hosts: `1` or `2`. -/
def hostDenominator (j : ℕ) : ℕ := bif isHostFunction j then 1 else 2

/-- The denominator is positive. -/
theorem hostDenominator_pos (j : ℕ) : 0 < hostDenominator j :=
    by unfold hostDenominator; cases isHostFunction j <;> decide

/-- Each function is an integral of a host or has a row in `endRows`. -/
theorem numeratorRow_mem : ∀ j < 434, isHostFunction j = true ∨ numeratorRow j ∈ endRows ∧
    (numeratorRow j).2.1 = fnKey j := by
  decide +kernel

/-- The function `j` is the sum over `hostTerms j`, divided by the denominator. -/
theorem sum_hostTerms {j : ℕ} (hj : j < 434) {d z : ℝ} (hd : Irr d) (h0 : 0 < d) (hz : z ≤ 1) :
    ((hostTerms j).map fun u => (u.2.2 : ℂ) * (z :
        ℂ) ^ u.2.1 * prob.packVal 14 d z u.1).sum / hostDenominator j =
      (half j : ℂ) * probAll.packVal 14 d z (fnKey j) := by
  cases h : isHostFunction j with
  | true =>
    have h1 : fnKey j / 16 ^ 14 < 17 := Nat.blt_eq.mp h
    have h2 : half j = 1 := by
      change (bif isHostFunction j then (1 : ℝ) else 1 / 2) = 1
      rw [h]; rfl
    rw [hostTerms, hostDenominator, h, h2, val_host ⟨_, h1⟩ d z (fnKey j) rfl]
    simp
  | false =>
    obtain ⟨h1, h2⟩ := (numeratorRow_mem j hj).resolve_left (by rw [h]; exact Bool.false_ne_true)
    have h3 : half j = 1 / 2 := by
      change (bif isHostFunction j then (1 : ℝ) else 1 / 2) = 1 / 2
      rw [h]; rfl
    rw [hostTerms, hostDenominator, h, h3, ← h2, endRows_eq h1 hd h0 hz]
    simp only [Bool.cond_false]
    push_cast; ring

/-! ### On the mass shell -/

/-- The coefficient of the label `y` in the function `j` on the mass shell. -/
def shellCoefficient (j y : ℕ) : ℚ :=
  ((hostTerms j).map fun u => if u.1 = y then (u.2.2 : ℚ) else 0).sum / hostDenominator j

/-- On the mass shell the function `j` is the sum over the labels with the coefficients
`shellCoefficient j`. -/
theorem sum_shellCoefficient {j : ℕ} (hj : j < 434) {K : Finset ℕ}
    (hK : ∀ u ∈ hostTerms j, u.1 ∈ K) {d : ℝ}
    (hd : Irr d) (h0 : 0 < d) : ∑ y ∈ K, (shellCoefficient j y : ℂ) * Relations.val d y =
      (half j : ℂ) * probAll.packVal 14 d 1 (fnKey j) := by
  rw [← sum_hostTerms hj hd h0 le_rfl]
  simp only [shellCoefficient, Rat.cast_div, div_mul_eq_mul_div, ← sum_div, Rat.cast_natCast]
  congr 1
  generalize hostTerms j = l at hK
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, add_mul, sum_add_distrib]
    rw [ih fun v hv => hK v (List.mem_cons_of_mem _ hv)]
    congr 1
    rw [sum_eq_single_of_mem u.1 (hK u List.mem_cons_self) fun y _ h => by
      rw [ite_eq_right (Ne.symm h)]; simp]
    simp [Relations.val]

/-! ### Below the mass shell -/

/-- The function `j` times `hostDenominator j`, as the path uses it. -/
def hostCombination (j : ℕ) : Side := (hostTerms j).map fun u => (u.1, [(u.2.1, 0, u.2.2)])

/-- The combination `hostCombination j` has the value of the function `j`. -/
theorem sideVal_hostCombination {j : ℕ} (hj : j < 434) {d z : ℝ} (hd : Irr d) (h0 : 0 < d)
    (hz : z ≤ 1) :
    Path.sideVal (hostCombination j) d z / hostDenominator j =
        (half j : ℂ) * probAll.packVal 14 d z (fnKey j) := by
  rw [← sum_hostTerms hj hd h0 hz, Path.sideVal, hostCombination, List.map_map]
  congr 2
  refine List.map_congr_left fun u _ => ?_
  simp [Path.pv, Poly.eval]

/-- The real part of the combination near dimension four. -/
theorem re_sideVal_hostCombination {j : ℕ} (hj : j < 434) {t : ℝ} (ht : 0 < t) : ∀ᶠ d in toFour,
    (Path.sideVal (hostCombination j) d (1 - t)).re / hostDenominator j =
      half j * (probAll.packVal 14 d (1 - t) (fnKey j)).re := by
  filter_upwards [toFour_irr_real, Relations.TermLimit.eventually_pos toFour_nhds] with d h1 h2
  have h := congrArg Complex.re (sideVal_hostCombination hj h1 h2 (show 1 - t ≤ 1 by linarith))
  rwa [Complex.re_ofReal_mul, Complex.div_natCast_re] at h

/-- The test that a label belongs to a host and that its powers are in the range of a seed. -/
def isSeedLabel (κ : ℕ) : Bool := Nat.blt (κ / 16 ^ 14) 17 && (List.range 14).all fun a =>
  Nat.ble 1 (dgt κ a) && Nat.ble (dgt κ a) 14 && (Nat.blt a 11 || Nat.ble (dgt κ a) 6)

/-- All labels in the combinations pass the test `isSeedLabel`. -/
theorem isSeedLabel_hostCombination : ∀ j < 434,
    (hostCombination j).all (fun u => isSeedLabel u.1) = true := by decide +kernel

/-- All labels in the combinations are seeds of a host. -/
theorem seed_of_mem_hostCombination {j : ℕ} (hj : j < 434) : ∀ u ∈ hostCombination j, ∃ k : Fin 17,
    prob.Seed 14 k u.1 := by
  intro u hu
  have h := List.all_eq_true.1 (isSeedLabel_hostCombination j hj) u hu
  simp only [isSeedLabel, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range,
    Nat.blt_eq, Nat.ble_eq] at h
  refine ⟨⟨_, h.1⟩, rfl, fun a ha => (h.2 a ha).1, fun a ha h1 => ?_⟩
  rw [sec_N ⟨_, h.1⟩] at h1
  exact (h.2 a ha).2.resolve_left (not_lt.2 h1)

/-- The place of the function `j` in the tables, for the test `extTest`. -/
def extensionWitness (j : ℕ) : ExtRef := bif isHostFunction j then
    .plain [functions.findIdx fun u => Nat.beq u.1 (fnKey j)]
  else .num (endRows.findIdx fun r => Nat.beq r.2.1 (fnKey j))

/-- The combinations pass the test `extTest`, each with its witness. -/
theorem extTest_hostCombination : ∀ j < 434, extTest (hostCombination j) (extensionWitness j) =
    true := by decide +kernel

end QED.FourLoop.GroupV.SetThree
