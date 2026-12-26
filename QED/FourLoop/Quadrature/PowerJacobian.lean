/-
Released under Apache 2.0.
-/
module

public import QED.FourLoop.Quadrature.PowerDerivative

/-!
# The Jacobian and extension by zero to the unit cube
-/

@[expose] public section

open MeasureTheory Filter Topology
open QED.Integration.Feynman (simplexSet simplexPoint simplexPoint_mem_stdSimplex)
open QED.Integration.TwoLoop (sum_simplexPoint continuous_simplexPoint ae_simplexPoint_ne_zero)
namespace QFT.PowerSimplex
noncomputable section
variable {n : ℕ}
open Matrix
open QED.Integration.TwoLoop (simplexPoint_castSucc simplexPoint_last)
variable {k : ℕ} {x : Point n}

theorem correction (hk : 0 < k) (hx : x ∈ inside n) :
    1 + grad k x ⬝ᵥ x = (1 - ∑ i, x i)^(k-1) / scale k x := by
  have hh (y : ℝ) : y^(k-1) * y = y^k := by rw [← pow_succ,Nat.sub_add_cancel hk]
  simp only [grad,dotProduct,div_mul_eq_mul_div,sub_mul,← Finset.sum_div,Finset.sum_sub_distrib,
    ← Finset.mul_sum,hh]
  have hp := scale_pos k hx
  field_simp
  rw [expanded]
  have hg := hh (1-∑ i, x i)
  linear_combination -hg

def product (x : Point n) := ∏ i, simplexPoint x i
def jac (k : ℕ) (x : Point n) : ℝ :=
  (k:ℝ)^n * product x^(k-1) / scale k x ^ (n+1)

theorem product_pos (hx : x ∈ inside n) : 0 < product x :=
  Finset.prod_pos fun i _ => hx i

theorem det (hk : 0 < k) (hx : x ∈ inside n) : (deriv k x).det = jac k x := by
  change LinearMap.det (matrix k x).toLin' = _
  rw [LinearMap.det_toLin',matrix,det_smul,Fintype.card_fin,det_mul,det_diagonal,
    det_one_add_replicateCol_mul_replicateRow,correction hk hx,jac,product,← Finset.prod_pow,
    Fin.prod_univ_castSucc]
  simp only [simplexPoint_last,simplexPoint_castSucc,div_pow,pow_succ _ n]
  ring

theorem jac_pos (hk : 0 < k) (hx : x ∈ inside n) : 0 < jac k x := by
  have := scale_pos k hx
  have := product_pos hx
  unfold jac
  positivity

def pull (k : ℕ) (f : Point n → ℂ) : Point n → ℂ :=
  (inside n).indicator fun x => jac k x • f (move k x)

theorem pull_inside (k : ℕ) (f : Point n → ℂ) (hx : x ∈ inside n) :
    pull k f x = jac k x • f (move k x) := Set.indicator_of_mem hx _

theorem pull_outside (k : ℕ) (f : Point n → ℂ) (hx : x ∉ inside n) :
    pull k f x = 0 := Set.indicator_of_notMem hx _

theorem integral (hk : 0 < k) (f : Point n → ℂ) :
    (∫ x in simplexSet n, f x) = ∫ x in cube n, pull k f x := by
  rw [setIntegral_congr_set ae_inside.symm]
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_inside.measurableSet
    (f:=move k) (f':=deriv k) (fun _ hx => (derivative hk hx).hasFDerivWithinAt) (inj hk) f
  rw [image hk] at h
  rw [h,pull,setIntegral_indicator isOpen_inside.measurableSet,
    Set.inter_eq_self_of_subset_right subcube]
  refine setIntegral_congr_fun isOpen_inside.measurableSet fun x hx => ?_
  rw [det hk hx,abs_of_pos (jac_pos hk hx)]

end
end QFT.PowerSimplex
end
