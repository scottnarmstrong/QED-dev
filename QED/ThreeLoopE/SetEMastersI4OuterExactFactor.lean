/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.ThreeLoopE.SetEMastersI4OuterExactPolyWeight
public import QED.ThreeLoopE.SetEMastersI4P1OuterAtomFinite

/-!
# Set (e), master I₄: finite dilogarithms of factored arguments

The order and leading coefficient of a factored argument are
computed from the factors that vanish at the designated endpoint.
-/

@[expose] public section

open Real

namespace QED.ThreeLoopE

def i4ExactNatPow (a : I4ExactRational) : ℕ → I4ExactRational
  | 0 => .constant 1
  | n + 1 => (i4ExactNatPow a n).mul a

private theorem exactNatPow_value (a : I4ExactRational) (y : ℝ) (n : ℕ) :
    (i4ExactNatPow a n).value y = a.value y ^ n := by
  induction n with
  | zero => simp [i4ExactNatPow, i4_exact_rational_value_constant]
  | succ n ih => rw [i4ExactNatPow, i4_exact_rational_value_mul, ih, pow_succ]

def i4ExactIntPow (a : I4ExactRational) : ℤ → I4ExactRational
  | .ofNat n => i4ExactNatPow a n
  | .negSucc n => (i4ExactNatPow a (n + 1)).inverse

private theorem exactIntPow_value (a : I4ExactRational) (y : ℝ) (n : ℤ) :
    (i4ExactIntPow a n).value y = a.value y ^ n := by
  cases n with
  | ofNat n => exact exactNatPow_value a y n
  | negSucc n =>
    rw [i4ExactIntPow, i4_exact_rational_value_inv, exactNatPow_value, zpow_negSucc]

/-- View the exact list of affine factors as a list of real affine factors. -/
noncomputable def i4ExactRealFactors (y : ℝ) (u : List (ℤ × I4ExactRational)) : List (ℤ × ℝ) :=
  u.map fun (p, r) => (p, r.value y)

/-- Calculate the sum of the vanishing orders and the product of the remaining factors. -/
def i4ExactLocalFactor (e s : I4ExactRational) :
    List (ℤ × I4ExactRational) → Option (ℤ × I4ExactRational)
  | [] => some (0, .constant 1)
  | (n, a) :: u => do
    let d ← e.subChecked a
    let o ← d.sign
    let (m, r) ← i4ExactLocalFactor e s u
    return (if o = .eq then n + m else m, (i4ExactIntPow (if o = .eq then s else d) n).mul r)

private theorem local_factor_cons (y : ℝ) (u : List (ℤ × I4ExactRational))
    (p : ℤ × I4ExactRational) :
    i4ExactRealFactors y (p :: u) = (p.1, p.2.value y) :: i4ExactRealFactors y u := rfl

theorem i4_exact_local_factor_sound {y : ℝ} (hy : 0 < y)
    {e s : I4ExactRational} {u : List (ℤ × I4ExactRational)} {n : ℤ} {r : I4ExactRational}
    (h : i4ExactLocalFactor e s u = some (n, r)) :
    i4OuterLocalOrder (i4ExactRealFactors y u) (e.value y) = n ∧
      i4OuterLocalUnit 1 (i4ExactRealFactors y u) (e.value y) (s.value y) 0 = r.value y := by
  induction u generalizing n r with
  | nil =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp [i4ExactRealFactors, i4OuterLocalOrder, i4OuterLocalUnit, i4_exact_rational_value_constant]
  | cons p u ih =>
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨m, R⟩, hR, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    obtain ⟨hO, hV⟩ := ih hR
    have hd' := i4_exact_rational_sub_checked_value hy hd
    have ho' : p.2.value y = e.value y ↔ o = .eq := by
      rw [eq_comm, ← sub_eq_zero, ← hd', i4_exact_rational_sign_eq_zero hy ho]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [i4OuterLocalOrder, i4OuterLocalUnit, one_mul] at hO hV
    simp only [local_factor_cons, i4OuterLocalOrder, i4OuterLocalUnit, List.map_cons,
      List.sum_cons, List.prod_cons, one_mul, hO, hV,
      i4_exact_rational_value_mul, exactIntPow_value]
    rw [i4OuterLocalAffine]
    by_cases h0 : o = .eq
    · simp only [ite_eq_left h0, ite_eq_left (ho'.2 h0), true_and]
    · have hne : p.2.value y ≠ e.value y := h0 ∘ ho'.1
      simp only [ite_eq_right h0, ite_eq_right hne, zero_add, mul_zero, add_zero, hd', true_and]

/-- Checked finite value of a dilogarithm of a factored argument. -/
def i4ExactFactorDilogValue (c : I4ExactRational) (u : List (ℤ × I4ExactRational))
    (e s : I4ExactRational) : Option I4ExactFiniteValue := do
  let (n, r) ← i4ExactLocalFactor e s u
  let R := c.mul r
  if n < 0 then
    let o ← R.sign
    return .sub (.mul (.constant (if o = .gt then 1 / 3 else -1 / 6)) .piSquared)
      (.mul (.constant (1 / 2)) (.pow (.logarithm R) 2))
  else return .dilogarithm (if n = 0 then R else .constant 0)

theorem i4_exact_factor_dilog_value_sound {y : ℝ} (hy : 0 < y)
    {c e s : I4ExactRational} {u : List (ℤ × I4ExactRational)} {F : I4ExactFiniteValue}
    (h : i4ExactFactorDilogValue c u e s = some F) :
    (let n := i4OuterLocalOrder (i4ExactRealFactors y u) (e.value y)
    let v := i4OuterLocalUnit (c.value y) (i4ExactRealFactors y u) (e.value y) (s.value y) 0
    if n < 0 then (if 0 < v then π ^ 2 / 3 else -π ^ 2 / 6) - (1 / 2) * log v ^ 2
    else i4RealDilog (0 ^ n * v)) = F.value y := by
  obtain ⟨⟨n, R⟩, hR, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  obtain ⟨hO, hV⟩ := i4_exact_local_factor_sound hy hR
  have hC : i4OuterLocalUnit (c.value y) (i4ExactRealFactors y u) (e.value y) (s.value y) 0 =
      (c.mul R).value y := by
    simp only [i4OuterLocalUnit, one_mul] at hV
    rw [i4OuterLocalUnit, hV, i4_exact_rational_value_mul]
  dsimp only
  rw [hO, hC]
  by_cases hn : n < 0
  · rw [ite_eq_left hn] at h ⊢
    obtain ⟨o, ho, h⟩ := Option.bind_eq_some_iff.mp h
    rw [← Option.some.inj h]
    simp only [I4ExactFiniteValue.value, I4ExactFiniteValue.constant,
      i4_exact_rational_value_constant,
      i4_exact_rational_sign_gt_zero hy ho]
    split <;> norm_num <;> ring
  · rw [ite_eq_right hn] at h ⊢
    rw [← Option.some.inj h]
    by_cases h0 : n = 0
    · simp [h0, I4ExactFiniteValue.value]
    · simp [h0, zero_zpow _ h0, I4ExactFiniteValue.value, i4_exact_rational_value_constant]

end QED.ThreeLoopE

end
