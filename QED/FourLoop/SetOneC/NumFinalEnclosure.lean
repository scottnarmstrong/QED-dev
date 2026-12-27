/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.SetOneC.NumFinal
public import QED.FourLoop.SetOneC.NumPathSystem
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Group I(c), decimals: the change of functions at `x = 1 / 2` and the enclosure

The first panel ends at `x = 1 / 2`, where the momentum is `K = 1 / 2`. There the functions of the
second form are combinations, with rational coefficients, of the functions of the first form and of
the two integrals. `start_change` gives the start values of the second form with their errors,
where the enclosures of `2 log 2` and `7 ζ(3)` enter. `coefficient_enclosure` combines the panels:
its hypotheses are the errors of the first panel, of the regular panels and of the last panel.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real QED.Polylog QED.TwoLoop.UnitVPLink
  QED.Quadrature.ListPoly

namespace QED.FourLoop.DressedLoop.Num.Final

open _root_.QED.FourLoop.DressedLoop.Num.Path

noncomputable section

/-! ### The change of functions -/

/-- The values at `x = 1 / 2` of the functions of the first form, followed by the constants `1`,
`2 log 2`, `7 ζ(3)` and by the integrals of the two integrands from `0` to `1 / 2`. -/
def startFun (j : Fin 20) : ℝ :=
  (firstVals (1 / 2) (outer (1 / 2)) ++ [∫ x in (0 : ℝ)..1 / 2, integrand polRow x,
    ∫ x in (0 : ℝ)..1 / 2, integrand polPi x]).getD j 0

/-- The functions of the second form at `x = 1 / 2` from those of `startFun`. -/
def change {F : Type*} [Field F] (y : Fin 20 → F) : Fin 20 → F :=
  ![y 0, (y 1 + y 16) / 2, y 2 / 2 - (y 1 + y 16), y 3 / 4, y 4 / 4, y 5, y 6, y 7 / 4, y 8 / 2,
    y 9 / 4 + y 8 / 2, y 10, y 11, 2 * y 12, y 13 / 4, y 14 / 4, y 18, y 19, y 15, y 16, y 17]

/-- The error of `change y` for the errors `η` of `y`. -/
def changeErr {F : Type*} [Field F] (η : Fin 20 → F) : Fin 20 → F :=
  ![η 0, (η 1 + η 16) / 2, η 2 / 2 + (η 1 + η 16), η 3 / 4, η 4 / 4, η 5, η 6, η 7 / 4, η 8 / 2,
    η 9 / 4 + η 8 / 2, η 10, η 11, 2 * η 12, η 13 / 4, η 14 / 4, η 18, η 19, η 15, η 16, η 17]

theorem change_eq : change startFun = secondFun (1 / 2) := by
  have hK : photonVar (1 / 2) = 1 / 2 := by unfold photonVar; norm_num
  funext i
  rw [secondFun, hK]
  fin_cases i <;>
    simp [change, startFun, firstVals, secondVals, partInt, integrand, -one_div] <;> ring

theorem change_sub {y q η : Fin 20 → ℝ} (h : ∀ j, |y j - q j| ≤ η j) (i : Fin 20) :
    |change y i - change q i| ≤ changeErr η i := by
  have b (j : Fin 20) := abs_le.mp (h j)
  fin_cases i <;> simp only [change, changeErr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val] <;> rw [abs_le] <;> constructor <;>
    linarith only [(b 0).1, (b 0).2, (b 1).1, (b 1).2, (b 2).1, (b 2).2, (b 3).1, (b 3).2,
      (b 4).1, (b 4).2, (b 5).1, (b 5).2, (b 6).1, (b 6).2, (b 7).1, (b 7).2, (b 8).1, (b 8).2,
      (b 9).1, (b 9).2, (b 10).1, (b 10).2, (b 11).1, (b 11).2, (b 12).1, (b 12).2, (b 13).1,
      (b 13).2, (b 14).1, (b 14).2, (b 15).1, (b 15).2, (b 16).1, (b 16).2, (b 17).1, (b 17).2,
      (b 18).1, (b 18).2, (b 19).1, (b 19).2]

theorem change_cast (y : Fin 20 → ℚ) (i : Fin 20) :
    ((change y i : ℚ) : ℝ) = change (fun j => (y j : ℝ)) i := by
  fin_cases i <;> simp [change]

theorem changeErr_cast (y : Fin 20 → ℚ) (i : Fin 20) :
    ((changeErr y i : ℚ) : ℝ) = changeErr (fun j => (y j : ℝ)) i := by
  fin_cases i <;> simp [changeErr]

/-- **The start values of the second form.** The functions at the end of the first panel are known
as combinations of `1`, `2 log 2` and `7 ζ(3)` with rational coefficients `a`, `b`, `c`, up to
`η`. The last hypothesis is an inequality between rational numbers. -/
theorem start_change {a b c η A w : Fin 20 → ℚ} {e : ℚ}
    (h : ∀ j, |startFun j - (a j + b j * (2 * log 2) + c j * (7 * zeta3))| ≤ η j)
    (ht : ∀ i, changeErr (fun j => η j + (|b j| + |c j|) / 10 ^ 100) i +
      |change (fun j => a j + b j * logValue + c j * zetaValue) i - A i| ≤ w i * e) (i : Fin 20) :
    |secondFun (1 / 2) i - A i| ≤ w i * e := by
  have h1 : ∀ j, |startFun j - ((a j + b j * logValue + c j * zetaValue : ℚ) : ℝ)| ≤
      ((η j + (|b j| + |c j|) / 10 ^ 100 : ℚ) : ℝ) := by
    intro j
    have e1 : startFun j - ((a j + b j * logValue + c j * zetaValue : ℚ) : ℝ) =
        (startFun j - (a j + b j * (2 * log 2) + c j * (7 * zeta3))) +
          b j * (2 * log 2 - logValue) + c j * (7 * zeta3 - zetaValue) := by push_cast; ring
    rw [e1]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h2 := mul_le_mul_of_nonneg_left log_enclosure (abs_nonneg (b j : ℝ))
    have h3 := mul_le_mul_of_nonneg_left zeta_enclosure (abs_nonneg (c j : ℝ))
    push_cast
    rw [add_div]
    rw [mul_one_div] at h2 h3
    linarith [h j]
  have h2 := change_sub h1 i
  rw [change_eq, ← change_cast, ← changeErr_cast] at h2
  have h3 : ((changeErr (fun j => η j + (|b j| + |c j|) / 10 ^ 100) i : ℚ) : ℝ) +
      |((change (fun j => a j + b j * logValue + c j * zetaValue) i : ℚ) : ℝ) - A i| ≤
        (w i : ℝ) * e := by exact_mod_cast ht i
  exact (abs_sub_le _ _ _).trans ((add_le_add_left h2 _).trans h3)

/-! ### The two integrands -/

/-- The equation of index `15` is the first integrand. -/
theorem sum_row {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∑ j : Fin 20, ev ((secondNum.getD 15 []).getD j []) x / ev secondDen x * secondFun x j =
      integrand polRow x := by
  rw [integrand, second_row_15 (at_point secondDen hx) _ (partInt polRow x) (partInt polPi x),
    row_eq_sum (n := 20) _ _ rfl]
  rfl

/-- The equation of index `16` is the second integrand. -/
theorem sum_pi {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∑ j : Fin 20, ev ((secondNum.getD 16 []).getD j []) x / ev secondDen x * secondFun x j =
      integrand polPi x := by
  rw [integrand, second_row_16 (at_point secondDen hx) _ (partInt polRow x) (partInt polPi x),
    row_eq_sum (n := 20) _ _ rfl]
  rfl

/-! ### The enclosure -/

/-- The integral over `(0, 1)` from the part up to `1 - b`, given by `partInt`, and the part at the
end `x = 1` in the variable `t = 1 - x`, where `g` is the derivative of `t ↦ partInt G (1 - t)`. -/
theorem integral_eq {G : ℝ → (Fin 15 → ℝ) → ℝ} {g : ℝ → ℝ} {b : ℝ} (hb0 : 0 < b) (hb : b ≤ 1 / 2)
    (hG : IntegrableOn (integrand G) (Ioo 0 1))
    (hg : ∀ t ∈ Ioo 0 b, g t = -integrand G (1 - t)) :
    ∫ x in Ioo 0 1, integrand G x = partInt G (1 - b) - ∫ t in Ioc 0 b, g t := by
  rw [glue (by norm_num : (0 : ℝ) < 1 / 2) (by linarith) (by linarith : 1 - b < 1) hG, reflect hg,
    ← sub_eq_add_neg]
  rfl

/-- **The enclosure of the coefficient of group I(c) from the panels.** The functions of the second
form are compared on the panel `k`, from `b k` to `b (k + 1)`, with `A k` at the left end and with
`B k` at the right end, in the weights `w k`. The panels `k < N` are regular, and the last panel
goes from `b N` to `1`. The hypothesis `hl` is its result, in the variable `t = 1 - x`, for the two
functions whose derivatives are the integrands. -/
theorem coefficient_enclosure {N : ℕ} {b : ℕ → ℝ} {A B w : ℕ → Fin 20 → ℝ} {e E : ℕ → ℝ}
    {v₁ v₂ δ₁ δ₂ : ℝ} {g₁ g₂ : ℝ → ℝ} (hb0 : b 0 = 1 / 2) (hbN : 1 / 2 ≤ b N) (hb1 : b N < 1)
    -- the first panel
    (h0 : ∀ i, |secondFun (1 / 2) i - A 0 i| ≤ w 0 i * e 0)
    -- the regular panels
    (hs : ∀ k < N, (∀ i, |secondFun (b k) i - A k i| ≤ w k i * e k) →
      ∀ i, |secondFun (b (k + 1)) i - B k i| ≤ w k i * E k)
    (hj : ∀ k < N, ∀ i, w k i * E k + |B k i - A (k + 1) i| ≤ w (k + 1) i * e (k + 1))
    -- the last panel
    (hg₁ : ∀ t ∈ Ioo 0 (1 - b N), g₁ t = -integrand polRow (1 - t))
    (hg₂ : ∀ t ∈ Ioo 0 (1 - b N), g₂ t = -integrand polPi (1 - t))
    (hl : (∀ i, |secondFun (b N) i - A N i| ≤ w N i * e N) →
      |secondFun (b N) 15 - (∫ t in Ioc 0 (1 - b N), g₁ t) - v₁| ≤ δ₁ ∧
        |secondFun (b N) 16 - (∫ t in Ioc 0 (1 - b N), g₂ t) - v₂| ≤ δ₂) :
    |coefficientIc - (v₁ + piValue * v₂)| ≤ δ₁ + 10 * δ₂ + |v₂| / 10 ^ 100 := by
  obtain ⟨h1, h2⟩ := hl (chain (Z := secondFun) (by rw [hb0]; exact h0) hs hj)
  have e1 := integral_eq (by linarith) (by linarith) integrable_polRow hg₁
  have e2 := integral_eq (by linarith) (by linarith) integrable_polPi hg₂
  rw [sub_sub_cancel] at e1 e2
  exact coefficient_le (by rw [e1]; exact h1) (by rw [e2]; exact h2)

end

end QED.FourLoop.DressedLoop.Num.Final

end
