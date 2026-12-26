/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.PowerJacobian

/-!
# Sufficient face decay for a continuous extension to the whole cube
-/

@[expose] public section

open MeasureTheory Filter Topology
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint continuous_simplexPoint ae_simplexPoint_ne_zero)
namespace QFT.PowerSimplex
noncomputable section
variable {n : ℕ}

variable {r : ℕ} {x : Point n} {f : Point n → ℂ} {C : ℝ}

/-- This bound lives on the open simplex. It neither evaluates a quotient on a
singular face nor charges any numerical error for that face. -/
def Estimate (r : ℕ) (f : Point n → ℂ) (C : ℝ) :=
  ∀ z ∈ inside n, ‖f z‖ * product z ≤ C * product z ^ (r:ℝ)⁻¹

def Controlled (r : ℕ) (f : Point n → ℂ) :=
  ContinuousOn f (inside n) ∧ ∃ C ≥ 0, Estimate r f C

theorem moved_product (k : ℕ) (hx : x ∈ inside n) :
    product (move k x) = product x ^ k / scale k x ^ (n+1) := by
  simp only [product,move,bary _ hx,Real.rpow_natCast,Finset.prod_div_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_pow]

theorem balance {k : ℕ} (hk : 0 < k) (hx : x ∈ inside n) :
    jac k x * product x = k ^ n * product (move k x) := by
  rw [jac,moved_product k hx,div_mul_eq_mul_div,mul_assoc,← pow_succ,Nat.sub_add_cancel hk,
    mul_div_assoc]

theorem rooted (hr : 0 < r) (hx : x ∈ inside n) :
    product (move (2*r) x) ^ (r:ℝ)⁻¹ =
      product x ^ 2 / (scale (↑(2*r : ℕ)) x ^ (n+1)) ^ (r:ℝ)⁻¹ := by
  have h := product_pos hx
  have hp := scale_pos (↑(2*r : ℕ)) hx
  rw [moved_product _ hx,pow_mul,Real.div_rpow (by positivity) (by positivity),
    Real.pow_rpow_inv_natCast (by positivity) hr.ne']

/-- The bound keeps one explicit factor of every barycentric coordinate. -/
def barrier (r : ℕ) (C : ℝ) (x : Point n) :=
  (↑(2*r : ℕ) : ℝ) ^ n * C * |product x| /
    |(scale (↑(2*r : ℕ)) x ^ (n+1)) ^ (r:ℝ)⁻¹|

theorem estimate_pull (hr : 0 < r) (hc : 0 ≤ C) (h : Estimate r f C) (x : Point n) :
    ‖pull (2*r) f x‖ ≤ barrier r C x := by
  have hk : 0 < 2*r := by omega
  by_cases hx : x ∈ inside n
  · rw [pull_inside _ _ hx,norm_smul,Real.norm_of_nonneg (jac_pos hk hx).le,
      barrier,abs_of_pos (product_pos hx),
      abs_of_pos (Real.rpow_pos_of_pos (pow_pos (scale_pos _ hx) _) _)]
    apply le_of_mul_le_mul_right _ (product_pos hx)
    have he := h (move (2*r) x) (maps _ hx)
    rw [rooted hr hx] at he
    rw [mul_right_comm, balance hk hx, mul_assoc, mul_comm (product _)]
    exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (↑(2*r : ℕ) : ℝ) ^ n)).trans_eq
      (by ring)
  · rw [pull_outside _ _ hx,norm_zero,barrier]
    positivity

end
end QFT.PowerSimplex
end
