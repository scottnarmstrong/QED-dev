/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.HeightRays
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Replace asymptotic growth by the coefficient norm of the numerator
-/

@[expose] public section
open Set QFT.PowerSimplex
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint simplexPoint_castSucc simplexPoint_last)
open Filter Topology
namespace QFT.Slopes
noncomputable section

variable {n : ℕ} {w : Weights n}

def height (p : Terms n) := ∑ j ∈ p.support, ‖p.coeff j‖
theorem height_nn (p : Terms n) : 0 ≤ height p := Finset.sum_nonneg fun _ _ => norm_nonneg _

def raisedW (w : Weights n) (k : ℕ) := fun i => w i ^ k

theorem Pos.raisedW (hw : Pos w) (k : ℕ) : Pos (raisedW w k) :=
  fun i => pow_pos (hw i) _

theorem Pos.prod (hw : Pos w) : 0 < ∏ i, w i := Finset.prod_pos fun i _ => hw i

def weight (w : Weights n) (j : Fin (n+1) →₀ ℕ) :=
  (∏ i ∈ j.support, w i ^ j i) * ∏ i, w i

theorem Pos.weight (hw : Pos w) (j : Fin (n+1) →₀ ℕ) : 0 < weight w j :=
  mul_pos (Finset.prod_pos fun i _ => pow_pos (hw i) _) hw.prod

theorem along (p : Terms n) (w : Weights n) (k : ℕ) :
    seq p.support (weight w) (fun j => p.coeff j) k =
      MvPolynomial.eval (castW (raisedW w k)) p * ((∏ i, raisedW w k i:ℝ):ℂ) := by
  conv => rhs; lhs; rhs;rw [p.as_sum]
  simp only [MvPolynomial.eval_sum,MvPolynomial.eval_monomial,Finsupp.prod,Finset.sum_mul,seq,
    weight,castW,raisedW,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_pow,
    mul_pow,Finset.prod_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc,←Finset.prod_pow]
  congr 2
  exact Finset.prod_congr rfl fun _ _ => by rw [←pow_mul,←pow_mul,Nat.mul_comm]

theorem along_norm (p : Terms n) (hw : Pos w) (k : ℕ) :
    ‖seq p.support (weight w) (fun j => p.coeff j) k‖ =
      ‖MvPolynomial.eval (castW (raisedW w k)) p‖ * ∏ i, raisedW w k i := by
  rw [along,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw.raisedW k).prod.le]

theorem height_le {p : Terms n} (hw : Pos w) {B K : ℝ} (hB : 0 ≤ B)
    (h : ∀ᶠ k : ℕ in atTop,
      ‖MvPolynomial.eval (castW (raisedW w k)) p‖ * ∏ i, raisedW w k i ≤ K * B^k) :
    ‖MvPolynomial.eval (castW w) p‖ * ∏ i, w i ≤ height p * B := by
  have ht := ray_height (s:=p.support) (b:=weight w) (c:=fun j => p.coeff j)
    (K:=K) (fun j _ => (hw.weight j).le) hB (by simpa only [along_norm p hw] using h)
  rw [along_norm p hw,show raisedW w 1 = w by funext i;rw [raisedW,pow_one]] at ht
  exact ht

end
end QFT.Slopes
end
