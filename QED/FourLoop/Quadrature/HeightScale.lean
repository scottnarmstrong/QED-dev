/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.HeightFloor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Undo the change in normalization along a power ray
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open Filter Topology
namespace QFT.Slopes
noncomputable section

variable {n d e r : ℕ} {x : Point n} {g : Point n → ℝ} {f : Point n → ℂ} {w : Weights n}
variable {p : Terms n} {c K : ℝ}

theorem Pos.product (hw : Pos w) :
    QFT.PowerSimplex.product (point w) = (∏ i, w i) / mass w ^ (n+1) := by
  simp only [QFT.PowerSimplex.product,hw.coord,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

theorem mass_simplex (x : Point n) : mass (simplexPoint x) = 1 := sum_simplexPoint _

theorem point_simplex (x : Point n) : point (simplexPoint x) = x := by
  funext i
  simp only [point,simplexPoint_castSucc,mass_simplex,div_one]

theorem power_min (hx : x ∈ inside n) (k : ℕ) :
    1 ≤ ((n:ℝ)+1)^k * mass (raisedW (simplexPoint x) k) := by
  obtain ⟨j,_,hh⟩ := Finset.exists_max_image Finset.univ (simplexPoint x) Finset.univ_nonempty
  have h₁ := (max_coord hx j (fun i => hh i (Finset.mem_univ i)) j).1
  have h := one_le_pow₀ h₁ (n:=k)
  rw [mul_pow] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Finset.single_le_sum (f:=raisedW (simplexPoint x) k)
    (fun i _ => (pow_pos (hx i) k).le) (Finset.mem_univ j)

theorem power_prod (hx : x ∈ inside n) (k : ℕ) :
    product (point (raisedW (simplexPoint x) k)) ≤
      (product x * ((n:ℝ)+1)^(n+1))^k := by
  have hw : Pos (simplexPoint x) := hx
  have hp := (hw.raisedW k).total
  rw [(hw.raisedW k).product,div_le_iff₀ (by positivity),mul_pow,mul_assoc,←pow_mul,
    Nat.mul_comm (n+1),pow_mul,←mul_pow]
  rw [show (∏ i, raisedW (simplexPoint x) k i) = product x ^ k from Finset.prod_pow ..]
  exact le_mul_of_one_le_right (pow_pos (product_pos hx) _).le (one_le_pow₀ (power_min hx k))

theorem power_envelope (hx : x ∈ inside n) (hr : n+1 ≤ r) (k : ℕ) :
    product (point (raisedW (simplexPoint x) k)) ^ (r:ℝ)⁻¹ ≤
      (product x ^ (r:ℝ)⁻¹ * ((n:ℝ)+1))^k := by
  have hw : Pos (simplexPoint x) := hx
  have hp := product_pos (hw.raisedW k).inside
  have hh := product_pos hx
  have hr' : 0 < r := by omega
  have h1 : 1 ≤ (n:ℝ)+1 := by simp
  refine (Real.rpow_le_rpow hp.le (power_prod hx k) (by positivity : 0 ≤ (r:ℝ)⁻¹)).trans ?_
  rw [←Real.rpow_natCast_mul (by positivity),mul_comm (k:ℝ),Real.rpow_mul_natCast (by positivity),
    Real.mul_rpow hh.le (by positivity)]
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ h1 hr)
    (by positivity : 0 ≤ (r:ℝ)⁻¹)).trans_eq ?_
  exact Real.pow_rpow_inv_natCast (by positivity) hr'.ne'

end
end QFT.Slopes
end
