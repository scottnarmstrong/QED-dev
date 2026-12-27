/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.SetTwoB.TwinSpaceChain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decimals of the coefficient of group II(b) from finite tests

The last step of the computation: all data are parameters.

* `listValue`, `listError`: start values and their errors as lists of integers.
* `endTest`: the values at the end of the last panel against the start values of an end point.
* `value_of_parts`: the enclosure of the coefficient from the start values, the two chains of
  panels from `u = 1 / 3`, and the two end points.
-/

@[expose] public section

open Real Set MeasureTheory
open QED.Quadrature.Residual (Code codeVal nil)
namespace QED.ChainPilot.Twin.Space.Value
noncomputable section
open Space.Path (pathFun order)

/-! ### The start values as lists -/

/-- The position of the function `k` in the order of the data. -/
def position (k : Fin 54) : ℕ := if k.1 < 40 then k.1 + 2 else if k.1 = 40 then 0 else
  if k.1 < 47 then k.1 + 1 else if k.1 = 47 then 1 else k.1

theorem position_order (i : Fin 54) : position (order i) = i := by revert i; decide +kernel

/-- The values `c / 2 ^ q`, where the list `c` is in the order of the data. -/
def listValue (q : ℕ) (c : List ℤ) (k : Fin 54) : ℚ := c.getD (position k) 0 / 2 ^ q
/-- The errors `η / 2 ^ q`, where the list `η` is in the order of the data. -/
def listError (q : ℕ) (η : List ℕ) (k : Fin 54) : ℚ := η.getD (position k) 0 / 2 ^ q

/-! ### The end of the last panel -/

/-- The values of the polynomials at `X = u`, with the errors `w_i E / 2 ^ q`, against the values
`z_i / 2 ^ r` with the errors `δ_i / 2 ^ r`. -/
def endTest (a p q r : ℕ) (u : ℤ) (E : ℕ) (P : List Code) (w : List ℕ) (z : ℕ → ℤ) (δ : ℕ → ℕ) :
    Bool :=
  (List.range 54).all fun i => Nat.ble
    (Nat.add (Nat.mul (Nat.mul (w.getD i 0) E) (Nat.pow 2 (Nat.add p r)))
      (Nat.mul (Int.sub (Int.mul (codeVal a u (P.getD i nil)) (Int.ofNat (Nat.pow 2 r)))
        (Int.mul (z i) (Int.ofNat (Nat.pow 2 p)))).natAbs (Nat.pow 2 q)))
    (Nat.mul (δ i) (Nat.pow 2 (Nat.add p q)))

theorem endTest_get {a p q r : ℕ} {u : ℤ} {E : ℕ} {P : List Code} {w : List ℕ} {z : ℕ → ℤ}
    {δ : ℕ → ℕ} (h : endTest a p q r u E P w z δ = true) (i : Fin 54) :
    (w.getD i 0 : ℚ) * (E / 2 ^ q) + |valueAt a p (P.getD i nil) u - (z i : ℚ) / 2 ^ r| ≤
      (δ i : ℚ) / 2 ^ r := by
  rw [endTest, List.all_eq_true] at h
  have h₁ : w.getD i 0 * E * 2 ^ (p + r) + (codeVal a u (P.getD i nil) * ((2 ^ r : ℕ) : ℤ) -
      z i * ((2 ^ p : ℕ) : ℤ)).natAbs * 2 ^ q ≤ δ i * 2 ^ (p + q) :=
    Nat.le_of_ble_eq_true (h i (List.mem_range.mpr i.2))
  have h₂ := (Nat.cast_le (α := ℚ)).mpr h₁
  push_cast [Nat.cast_natAbs, pow_add] at h₂
  have e : (codeVal a u (P.getD i nil) : ℚ) / 2 ^ p - (z i : ℚ) / 2 ^ r =
      (codeVal a u (P.getD i nil) * 2 ^ r - z i * 2 ^ p) / (2 ^ p * 2 ^ r) := by field_simp
  rw [valueAt_int, e, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ p * 2 ^ r)]
  have h₃ := div_le_div_of_nonneg_right h₂ (by positivity : (0 : ℚ) ≤ 2 ^ p * 2 ^ r * 2 ^ q)
  refine le_trans (le_of_eq ?_) (h₃.trans (le_of_eq ?_)) <;> field_simp

/-! ### The result -/

/-- The approximate value of the coefficient: `I₀`, `I₁` belong to the two end points, `J₀`, `J₁`
to the chains from `u = 1 / 3` down and up. -/
def total (I₀ J₀ J₁ I₁ : ℚ) : ℚ := -(I₀ - J₀ + J₁ + I₁) / 4

/-- **Decimals of group II(b) from the parts of the computation.** The group has a coefficient, and
every coefficient of the group agrees with `v` up to `1 / 10 ^ N`.

* `start`, `first`: the start values at `u = 1 / 3`, given by lists, and their comparison with the
  first panel at the point `X = m / n`;
* `low`, `high`: the chains of panels to `u = b₀` and to `u = 1 - b₁`;
* `lowEnd`, `highEnd`: the integrals over the two ends, if the functions at `b₀` and `1 - b₁` have
  the values which the chains give;
* `bound`: an inequality between rational numbers. -/
theorem value_of_parts {N : ℕ} {b₀ b₁ v : ℚ} (hb₀ : 0 < b₀ ∧ b₀ ≤ 1 / 3)
    (hb₁ : 0 < b₁ ∧ b₁ ≤ 2 / 3)
    {a p q : ℕ} {m : ℤ} {n E : ℕ} {P : List Code} {w : List ℕ} {c : List ℤ} {η : List ℕ}
    (start : Sys.StartStatement (fun k => (listValue q c k : ℝ)) fun k => (listError q η k : ℝ))
    (first : startTest a p q m n E P w c η = true)
    {A₀ w₀ A₁ w₁ : Fin 54 → ℚ} {e₀ e₁ J₀ J₁ ε₀ ε₁ : ℚ}
    (low : Passage (1 / 3) b₀ (fun i => valueAt a p (P.getD i nil) (m / n))
      (fun i => (w.getD i 0 : ℚ)) (E / 2 ^ q) A₀ w₀ e₀ J₀ ε₀)
    (high : Passage (1 / 3) (1 - b₁) (fun i => valueAt a p (P.getD i nil) (m / n))
      (fun i => (w.getD i 0 : ℚ)) (E / 2 ^ q) A₁ w₁ e₁ J₁ ε₁)
    {I₀ I₁ δ₀ δ₁ : ℚ}
    (lowEnd : (∀ i, |pathFun b₀ i - A₀ i| ≤ (w₀ i : ℝ) * e₀) →
      |(∫ y in Ioc (0 : ℝ) 1, (b₀ : ℝ) * density (b₀ * y)) - I₀| ≤ δ₀)
    (highEnd : (∀ i, |pathFun (1 - b₁) i - A₁ i| ≤ (w₁ i : ℝ) * e₁) →
      |(∫ y in Ioc (0 : ℝ) 1, (b₁ : ℝ) * density (1 - b₁ * y)) - I₁| ≤ δ₁)
    (bound : |total I₀ J₀ J₁ I₁ - v| + (δ₀ + ε₀ + ε₁ + δ₁) / 4 ≤ 1 / 10 ^ N) :
    (∃ A, Coefficient A) ∧ ∀ A, Coefficient A → |A - v| ≤ 1 / 10 ^ N := by
  obtain ⟨h₁, h₂⟩ := value_enclosure hb₀ hb₁ start
    (start_compare first (fun i => by rw [listValue, position_order])
      fun i => by rw [listError, position_order]) low high lowEnd highEnd bound
  refine ⟨⟨_, h₁⟩, fun A hA => ?_⟩
  rwa [FourLoop.coefficient_IIb_iff.mp hA, ← FourLoop.coefficient_IIb_iff.mp h₁]

/-- **The coefficient of group II(b)**: `Twin.result` is the coefficient of the group, and it agrees
with `v` up to `1 / 10 ^ N`. -/
theorem result_near {N : ℕ} {v : ℚ}
    (h : (∃ A, Coefficient A) ∧ ∀ A, Coefficient A → |A - v| ≤ 1 / 10 ^ N) :
    Coefficient Twin.result ∧ |Twin.result - v| ≤ 1 / 10 ^ N :=
  ⟨FourLoop.isOrderNineShareLimit_IIb, h.2 _ FourLoop.isOrderNineShareLimit_IIb⟩

end
end QED.ChainPilot.Twin.Space.Value
end
